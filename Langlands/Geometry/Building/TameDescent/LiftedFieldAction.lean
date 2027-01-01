import Langlands.Geometry.Building.TameDescent.TameLiftedEmbedding
import Langlands.Geometry.Building.TameDescent.IntegerBuildingChartRigidity
import Langlands.Geometry.Building.TameDescent.IntegerFieldBuildingComparison
import Langlands.Geometry.Building.TameDescent.UpperGroupComparison
import Langlands.Geometry.Building.TameDescent.TowerAction
import Langlands.Geometry.Building.FullValidity.DatumTransport.Base
import Langlands.Geometry.Building.Admissible.ClosestPoint.Valuation
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer
import Langlands.Galois.Local.SeparableUnramifiedCompositum
import Langlands.GroupScheme.IntegralModel.InnerSemilinearCoherence
import Langlands.GroupScheme.IntegralModel.SemilinearPoints
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality

/-! # The upper field action in a tower of scalar extensions -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building
namespace LiftComparison

open DatumTransport

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 100000

section Fields

variable (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

local notation "L" => inertiaFixedField l
local notation "Ω" => SeparableClosure l

theorem order_invariant (σ : L ≃+* L) (x : Lˣ) :
    IntegerValuation.order (MaximalUnramified.valuation l) (Units.map σ.toMonoidHom x) =
      IntegerValuation.order (MaximalUnramified.valuation l) x := by
  have h := MaximalUnramified.valuation_invariant_of_pow l L (MaximalUnramified.valuation l)
    (MaximalUnramified.valuation_surjective l) (e := 1) (fun a => (pow_one _).symm) σ x
  unfold IntegerValuation.order
  rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd]
  exact congrArg (fun y : WithZero (Multiplicative ℤ) => ((-WithZero.log y : ℤ) : ℝ)) h

variable (F : Type u) [Field F] [Algebra F l] [IsGalois F l]
  [Algebra F (inertiaFixedField l)] [IsScalarTower F l (inertiaFixedField l)]

theorem lift_aut (σ : l ≃ₐ[F] l) : ∃ τ : L ≃ₐ[F] L, τ.restrictNormal l = σ := by
  let : Algebra F Ω := Algebra.compHom Ω (algebraMap F l)
  let : IsScalarTower F l Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : IsSepClosure F Ω := ⟨IsSepClosure.sep_closed l, Algebra.IsSeparable.trans F l Ω⟩
  let s := σ.liftNormal Ω
  have hs (x : Ω) (hx : x ∈ L) : s x ∈ L := by
    rw [inertiaFixedField_eq_adjoin_teichSet] at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, hm, hp⟩ := hx
      exact teichSet_subset_inertiaFixedField l ⟨m, hm, by rw [← map_pow, hp, map_one]⟩
    | algebraMap x =>
      rw [show s (algebraMap l Ω x) = _ from σ.liftNormal_commutes Ω x]
      exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | inv _ _ hx => rw [map_inv₀]; exact inv_mem hx
    | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  let t : L →ₐ[F] L := {
    toFun := fun x => ⟨s x, hs _ x.property⟩
    map_one' := Subtype.ext (map_one s)
    map_mul' := fun x y => Subtype.ext (map_mul s _ _)
    map_zero' := Subtype.ext (map_zero s)
    map_add' := fun x y => Subtype.ext (map_add s _ _)
    commutes' := fun x => by
      rw [IsScalarTower.algebraMap_apply F l L]
      exact Subtype.ext (s.commutes x) }
  let : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.trans F l L
  let τ := AlgEquiv.ofBijective t (Algebra.IsAlgebraic.algHom_bijective t)
  refine ⟨τ, ?_⟩
  ext x
  apply (algebraMap l L).injective
  rw [τ.restrictNormal_commutes]
  exact Subtype.ext (σ.liftNormal_commutes Ω x)

end Fields

section Action

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
  (G : GroupScheme (Spec (CommRingCat.of F)))
  {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
  (f : H ≅ baseChanged F E G)
  {v : Valuation E (WithZero (Multiplicative ℤ))} (B : IntegerValuationBuildingData v H)

def act (σ : E ≃ₐ[F] E) : rationalPoints H ≃* rationalPoints H :=
  ((pointsEquiv f).trans (rationalConjugate F E G σ)).trans (pointsEquiv f).symm

omit [IsAffineHom H.X.hom] in
theorem act_apply (σ : E ≃ₐ[F] E) (x : rationalPoints H) :
    (act F E G f σ).toMonoidHom x =
      rationalPoints.map f.inv (rationalConjugate F E G σ (rationalPoints.map f.hom x)) := by
  simp only [act, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply, pointsEquiv_apply,
    pointsEquiv_symm_apply]

private theorem exists_chart (σ : E ≃ₐ[F] E)
    (hv : ∃ t : Eˣ, IntegerValuation.order v t = 1)
    (hσ : ∀ x : Eˣ, IntegerValuation.order v (Units.map σ.toMonoidHom x) =
      IntegerValuation.order v x) :
    ∃ (Φ : Equiv.Perm B.ReducedBuilding) (c : rationalPoints H)
      (a : B.Apartment ≃ᵃ[ℝ] B.Apartment),
      B.apartment.IsChartIso B.apartment (act F E G f σ).toMonoidHom c a Φ := by
  let : Algebra E E := σ.toRingEquiv.toRingHom.toAlgebra
  let g : baseChanged E E H ≅ H := (GroupScheme.baseChange (baseMap E E)).mapIso f ≪≫
    galoisDescentIso F E G σ ≪≫ f.symm
  have hg : (rationalPoints.map g.hom).comp (rationalExtend E E H) =
      (act F E G f σ).toMonoidHom := by
    apply MonoidHom.ext
    intro x
    rw [MonoidHom.comp_apply, act_apply]
    rw [show g.hom = (GroupScheme.baseChange (baseMap E E)).map f.hom ≫
      (galoisDescentIso F E G σ).hom ≫ f.inv from rfl, rationalPoints.map_comp_apply,
      rationalPoints.map_comp_apply, ← rationalExtend_map]
    apply congrArg (rationalPoints.map f.inv)
    rw [rationalExtend_hom_eq_baseChangeSectionHom]
    exact IntegralModel.galoisDescentIso_baseChangeBasePoint F E G σ _
  obtain ⟨x, hx⟩ := hv
  obtain ⟨c, _, a, Φ, _, hΦ⟩ := B.exists_chartIso_of_fieldIso B g σ.bijective hσ
    ⟨x, by rw [hx]; exact one_ne_zero⟩
  rw [hg] at hΦ
  exact ⟨Φ, c, a, hΦ⟩

theorem exists_action (hv : ∃ t : Eˣ, IntegerValuation.order v t = 1)
    (hinv : ∀ (σ : E ≃ₐ[F] E) (x : Eˣ), IntegerValuation.order v
      (Units.map σ.toMonoidHom x) = IntegerValuation.order v x) :
    ∃ S : (E ≃ₐ[F] E) →* Equiv.Perm B.ReducedBuilding,
      ∀ σ, ∃ (c : rationalPoints H) (a : B.Apartment ≃ᵃ[ℝ] B.Apartment),
        B.apartment.IsChartIso B.apartment (act F E G f σ).toMonoidHom c a (S σ) := by
  choose Φ c a h using fun σ => exists_chart F E G f B σ hv (hinv σ)
  refine ⟨⟨⟨Φ, ?_⟩, ?_⟩, fun σ => ⟨c σ, a σ, h σ⟩⟩
  · have hone : (act F E G f 1).toMonoidHom = MonoidHom.id _ := by
      apply MonoidHom.ext
      intro x
      change (pointsEquiv f).symm (rationalConjugate F E G 1 (pointsEquiv f x)) = x
      rw [rationalConjugate_one, MulEquiv.symm_apply_apply]
    have h1 := h 1
    rw [hone] at h1
    exact IntegerValuationBuildingData.chartIso_eq (B := B) (C := B) hv hv
      Function.surjective_id h1 (KPApartmentData.IsChartIso.refl _)
  · intro σ τ
    have hcomp : (act F E G f σ).toMonoidHom.comp (act F E G f τ).toMonoidHom =
        (act F E G f (σ * τ)).toMonoidHom := by
      apply MonoidHom.ext
      intro x
      simp only [act, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
        MulEquiv.apply_symm_apply, rationalConjugate_mul]
    have hστ := (h τ).trans (h σ)
    rw [hcomp] at hστ
    exact IntegerValuationBuildingData.chartIso_eq (B := B) (C := B) hv hv
      (act F E G f (σ * τ)).surjective (h _) hστ

end Action

section Towers

set_option maxHeartbeats 300000

private theorem cancel_map {E : Type u} [Field E]
    {H J : GroupScheme (Spec (CommRingCat.of E))} (f : H ≅ J) (x : rationalPoints H) :
    rationalPoints.map f.inv (rationalPoints.map f.hom x) = x :=
  rationalPoints.map_iso_inv_hom f.symm x

variable (F E L : Type u) [Field F] [Field E] [Field L]
  [Algebra F E] [Algebra E L] [Algebra F L] [IsScalarTower F E L]
  (G : GroupScheme (Spec (CommRingCat.of F)))

theorem act_tower (σ : L ≃ₐ[E] L) :
    (act F L G (towerBaseChangeIso F E L G) (σ.restrictScalars F)).toMonoidHom =
      (rationalConjugate E L (baseChanged F E G) σ).toMonoidHom := by
  apply MonoidHom.ext
  intro x
  rw [act_apply, ← towerBaseChangeIso_map_rationalConjugate F E L G σ x]
  exact cancel_map (towerBaseChangeIso F E L G)
    (rationalConjugate E L (baseChanged F E G) σ x)

theorem act_over {H : GroupScheme (Spec (CommRingCat.of L))}
    (f : H ≅ baseChanged F L G) (σ : L ≃ₐ[E] L) :
    let d := f ≪≫ (towerBaseChangeIso F E L G).symm
    (act F L G f (σ.restrictScalars F)).toMonoidHom =
      (rationalPoints.map d.inv).comp
        ((rationalConjugate E L (baseChanged F E G) σ).toMonoidHom.comp
          (rationalPoints.map d.hom)) := by
  intro d
  unfold d
  apply MonoidHom.ext
  intro x
  rw [act_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, rationalPoints.map_comp_apply, rationalPoints.map_comp_apply,
    MulEquiv.coe_toMonoidHom, towerBaseChangeIso_map_rationalConjugate F E L G σ,
    rationalPoints.map_iso_inv_hom]

theorem map_lift (x : rationalPoints (baseChanged F E G)) :
    rationalExtend E L (baseChanged F E G) x =
      rationalPoints.map (towerBaseChangeIso F E L G).inv (relativeRationalExtend F E L G x) := by
  exact (cancel_map (towerBaseChangeIso F E L G)
    (rationalExtend E L (baseChanged F E G) x)).symm.trans
      (congrArg (rationalPoints.map (towerBaseChangeIso F E L G).inv)
        (towerBaseChangeIso_map_extend F E L G x))

end Towers

end LiftComparison
end Langlands.Geometry.Building

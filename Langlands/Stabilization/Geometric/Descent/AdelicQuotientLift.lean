import Langlands.Stabilization.Geometric.Descent.AdelicInducedCocycle
import Langlands.Stabilization.Geometric.Descent.CentralTranslation
import Langlands.GroupScheme.SplitUnipotentAffineTorsorProof
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Lifting adelic points of quotients by induced tori -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme Global

namespace QuotientLift

open SplitUnipotentAffineTorsor

variable {S : Scheme.{u}} {K H Q : GroupScheme S} {T : Over S} (q : H ⟶ Q) (y : T ⟶ Q.X)

/-- The pullback of the projection over a test point of the quotient. -/
def cover : Over T.left := Over.mk (Limits.pullback.fst y.left q.hom.hom.left)

/-- Tautological lift on the pullback. -/
def point : (Over.map T.hom).obj (cover q y) ⟶ H.X :=
  Over.homMk (Limits.pullback.snd y.left q.hom.hom.left) (by
    rw [← Over.w q.hom.hom, ← Category.assoc, ← Limits.pullback.condition,
      Category.assoc, Over.w y]
    rfl)

theorem point_map : (point q y).left ≫ q.hom.hom.left = (cover q y).hom ≫ y.left :=
  Limits.pullback.condition.symm

private theorem constant {Z : Over T.left} (a b : Z ⟶ cover q y) :
    let g := (baseChangePointsEquiv T.hom H (cover q y)).symm (point q y)
    let p := ((GroupScheme.baseChange T.hom).map q).hom.hom
    a ≫ g ≫ p = b ≫ g ≫ p := by
  dsimp only
  apply (baseChangePointsEquiv T.hom Q Z).injective
  rw [← Category.assoc, ← Category.assoc, baseChangePointsEquiv_comp,
    baseChangePointsEquiv_comp, baseChangePointsEquiv_naturality,
    baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change (a.left ≫ (point q y).left) ≫ q.hom.hom.left =
    (b.left ≫ (point q y).left) ≫ q.hom.hom.left
  rw [Category.assoc, Category.assoc, point_map, Over.w_assoc, Over.w_assoc]

variable {q}

/-- A lift exists if the kernel cocycle on the pullback can be trivialized. -/
theorem exists_lift {j : K ⟶ H} [Mono j.hom.hom]
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q)
    (hK : ∀ ξ : Cocycle ((GroupScheme.baseChange T.hom).obj K) (cover q y), ξ.IsTrivial) :
    ∃ x : T ⟶ H.X, x ≫ q.hom.hom = y := by
  let := hq.1
  let := hq.2.1
  let := hq.2.2.1
  let U := cover q y
  let : EffectiveEpi U.hom := inferInstanceAs
    (EffectiveEpi (Limits.pullback.fst y.left q.hom.hom.left))
  let g := (baseChangePointsEquiv T.hom H U).symm (point q y)
  let p := ((GroupScheme.baseChange T.hom).map q).hom.hom
  let i := ((GroupScheme.baseChange T.hom).map j).hom.hom
  have hval : ∀ {Z : Over T.left} (a b : Z ⟶ U),
      ∃ k : Z ⟶ ((GroupScheme.baseChange T.hom).obj K).X,
        k ≫ i = (Cocycle.coboundary g).toFun a b := by
    intro Z a b
    refine baseChange_exists_comp_eq T.hom hq.2.2.2 _ ?_
    change ((a ≫ g) * (b ≫ g)⁻¹) ≫ p = 1
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.assoc, Category.assoc,
      show a ≫ g ≫ p = b ≫ g ≫ p from constant q y a b, mul_inv_cancel]
  obtain ⟨t, ht⟩ := hK ((Cocycle.coboundary g).lift _ hval)
  let c := t ≫ i
  have hc {Z : Over T.left} (a b : Z ⟶ U) :
      (a ≫ c) * (b ≫ c)⁻¹ = (a ≫ g) * (b ≫ g)⁻¹ := by
    have h := Cocycle.lift_toFun _ _ hval a b
    rw [ht a b, MonObj.mul_comp, GrpObj.inv_comp] at h
    simp only [c, Category.assoc] at h ⊢
    exact h
  obtain ⟨s, hs, hs'⟩ := exists_section_of_forall_eq (c⁻¹ * g) fun {Z} a b => by
    rw [MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv, GrpObj.comp_inv]
    calc (a ≫ c)⁻¹ * (a ≫ g)
        = (a ≫ c)⁻¹ * ((a ≫ g) * (b ≫ g)⁻¹) * (b ≫ g) := by group
      _ = (a ≫ c)⁻¹ * ((a ≫ c) * (b ≫ c)⁻¹) * (b ≫ g) := by rw [hc]
      _ = (b ≫ c)⁻¹ * (b ≫ g) := by group
  let r : ((GroupScheme.baseChange T.hom).obj H).X.left ⟶ H.X.left :=
    Limits.pullback.fst H.X.hom T.hom
  have hr : r ≫ H.X.hom = ((GroupScheme.baseChange T.hom).obj H).X.hom ≫ T.hom :=
    Limits.pullback.condition
  refine ⟨Over.homMk (s ≫ r) ?_, ?_⟩
  · rw [Category.assoc, hr, ← Category.assoc, hs', Category.id_comp]
  · have he : baseChangePointsEquiv T.hom H U (c⁻¹ * g) ≫ q.hom.hom = point q y ≫ q.hom.hom := by
      rw [map_mul, map_inv, MonObj.mul_comp, GrpObj.inv_comp]
      have hz : baseChangePointsEquiv T.hom H U c ≫ q.hom.hom = 1 := by
        unfold c i
        rw [← baseChangePointsEquiv_comp, Category.assoc,
          baseChange_comp_comp_eq_one T.hom hq.2.2.2 t, map_one]
      rw [hz, inv_one, one_mul]
      unfold g
      rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    change (s ≫ r) ≫ q.hom.hom.left = y.left
    rw [← cancel_epi U.hom, ← Category.assoc, ← Category.assoc, hs]
    have h := congrArg (fun f => f.left) he
    change ((c⁻¹ * g).left ≫ r) ≫ q.hom.hom.left = (point q y).left ≫ q.hom.hom.left at h
    rw [h, point_map]

end QuotientLift

variable {F : Type u} [Field F] [NumberField F]
    {Z : CommGroupScheme (Spec (CommRingCat.of F))}
    {H Q : GroupScheme (Spec (CommRingCat.of F))} {j : Z.toGrp ⟶ H} {q : H ⟶ Q}

/-- Surjectivity on the full adelic group, including the restriction at almost all places. -/
theorem CentralQuotient.adelic_surjective (h : CentralQuotient j q) :
    Function.Surjective (AdelicGroupPoints.map F H Q q) := by
  let := h.closed.mono_overHom
  let := h.quotient.1
  let := h.quotient.2.1
  let := h.target.isAffineHom
  let : IsAffineHom (q.hom.hom.left ≫ Q.X.hom) := by
    rw [Over.w q.hom.hom]
    exact h.source.isAffineHom
  let : IsAffineHom q.hom.hom.left := IsAffineHom.of_comp _ Q.X.hom
  intro y
  change (Over.mk (algebraBaseMap F (Adeles F)) ⟶ Q.X) at y
  refine QuotientLift.exists_lift y h.quotient fun ξ => ?_
  let : IsAffineHom (QuotientLift.cover q y).hom :=
    MorphismProperty.pullback_fst y.left q.hom.hom.left inferInstance
  let : Flat (QuotientLift.cover q y).hom :=
    inferInstanceAs (Flat (Limits.pullback.fst y.left q.hom.hom.left))
  let : Surjective (QuotientLift.cover q y).hom :=
    inferInstanceAs (Surjective (Limits.pullback.fst y.left q.hom.hom.left))
  exact AdelicInduced.isTrivial F h.induced ξ

end Langlands.Stabilization.Geometric.Descent

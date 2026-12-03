import Langlands.Geometry.Building.TameDescent.UnramifiedUpperActionComparison
import Langlands.Geometry.Building.MaximalUnramifiedUniformizer

/-! # A common upper building for a finite unramified tower -/

set_option autoImplicit false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.KPBuildingDatum

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]


variable {D : KPBuildingDatum G} {D' : KPBuildingDatum (baseChanged F l G)}
  (P : D.UnramifiedFixedBuildingData) (Q : D'.UnramifiedFixedBuildingData)
  [finiteAlgebra : Algebra l (inertiaFixedField F)] [finiteTower : IsScalarTower F l (inertiaFixedField F)]

section UpperFieldMap

variable [upperAlgebra : Algebra (inertiaFixedField l) (inertiaFixedField F)]
variable [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
  inferInstance upperAlgebra.toSMul finiteAlgebra.toSMul]

local notation "K" => inertiaFixedField F
local notation "L" => inertiaFixedField l

include finiteTower upperTower

/-- The upper buildings are identified by an affine-root chart isomorphism that
intertwines coefficient conjugation over the finite field. -/
structure UpperBuildingComparison where
  equiv : Q.upper.ReducedBuilding ≃ P.upper.ReducedBuilding
  chart : ∃ (c : rationalPoints (baseChanged F K G))
    (s : (CommGroupScheme.baseChange (baseMap L K)).obj Q.upper.S ≅ P.upper.S)
    (a : Q.upper.Apartment ≃ᵃ[ℝ] P.upper.Apartment),
    (GroupScheme.baseChange (baseMap L K)).map Q.upper.i ≫ (upperGroupIso F l L K G).hom =
      CommGroupScheme.groupHom s.hom ≫ P.upper.i ≫ ((baseChanged F K G).innerIso c).hom ∧
    Q.upper.apartment.IsChartIso P.upper.apartment (upperGroupPointMap F l L K G) c a equiv
  intertwines : ∀ (τ : K ≃ₐ[l] K) (σ : L ≃ₐ[l] L),
    (∀ x, algebraMap L K (σ x) = τ (algebraMap L K x)) →
    ∀ y, equiv (Q.coeff.action σ y) = P.coeff.action (τ.restrictScalars F) (equiv y)

/-- Comparing the normalized valuations yields the common upper building. -/
theorem nonempty_upperBuildingComparison (e : L ≃ₐ[l] K)
    (he : ∀ x : L, algebraMap L K x = e x) (h : IsRamificationIndex F l 1) :
    Nonempty (UpperBuildingComparison P Q) := by
  have hbij : Function.Bijective (algebraMap L K) := by
    rw [show (algebraMap L K : L → K) = e from funext he]
    exact e.bijective
  have horder (x : Lˣ) : IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap L K).toMonoidHom x) =
      IntegerValuation.order (MaximalUnramified.valuation l) x := by
    unfold IntegerValuation.order
    rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd]
    change (((-WithZero.log (MaximalUnramified.valuation F
      (algebraMap L K (x : inertiaFixedField l)))) : ℤ) : ℝ) = _
    rw [he, h.inertiaFixedFieldEquiv_valuation e]
  have hv := MaximalUnramified.exists_order_eq_one l
  have hw := MaximalUnramified.exists_order_eq_one F
  have hν : ∃ x : Lˣ, IntegerValuation.order (MaximalUnramified.valuation l) x ≠ 0 := by
    obtain ⟨x, hx⟩ := hv
    exact ⟨x, hx.trans_ne one_ne_zero⟩
  obtain ⟨c, s, a, E, hs, hE⟩ := Q.upper.exists_chartIso_of_fieldIso P.upper
    (upperGroupIso F l L K G) hbij horder hν
  refine ⟨⟨E, ⟨c, s, a, hs, hE⟩, ?_⟩⟩
  intro τ σ hcomm y
  obtain ⟨b, hb⟩ := Q.chart σ
  obtain ⟨d, hd⟩ := P.chart (τ.restrictScalars F)
  exact IntegerValuationBuildingData.chartIso_intertwines hv hw
    (upperGroupPointMap_bijective F l L K G hbij).surjective
    (upperGroupPointMap_conjugate F l L K G σ τ hcomm) hE hb hd y

namespace UpperBuildingComparison

variable {P Q} (C : UpperBuildingComparison P Q)

/-- Extension of points from the finite field, expressed in the common upper group. -/
theorem equiv_emb_smul (g : rationalPoints (baseChanged F l G)) (y : D'.base.ReducedBuilding) :
    C.equiv (Q.emb (g • y)) = relativeRationalExtend F l K G g • C.equiv (Q.emb y) := by
  obtain ⟨c, s, a, hs, hE⟩ := C.chart
  rw [Q.equivariant, hE.smul_apply, upperGroupPointMap_extend]

/-- In the common upper building, the finite-field building is the fixed locus
of the automorphisms over the finite field. -/
theorem range_equiv_emb (e : L ≃ₐ[l] K) (he : ∀ x : L, algebraMap L K x = e x) :
    Set.range (C.equiv ∘ Q.emb) =
      {z | ∀ τ : K ≃ₐ[l] K, P.coeff.action (τ.restrictScalars F) z = z} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩ τ
    obtain ⟨σ, rfl⟩ := (e.autCongr).surjective τ
    have hy : Q.emb y ∈ Set.range Q.emb := Set.mem_range_self y
    rw [Q.range_eq] at hy
    have hσ := hy σ
    rw [Function.comp_apply, ← C.intertwines (e.autCongr σ) σ _ (Q.emb y), hσ]
    intro x
    rw [he, he, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AlgEquiv.symm_apply_apply]
  · intro hz
    have hm : C.equiv.symm z ∈ Set.range Q.emb := by
      rw [Q.range_eq]
      intro σ
      apply C.equiv.injective
      rw [C.intertwines (e.autCongr σ) σ _, C.equiv.apply_symm_apply]
      · exact hz (e.autCongr σ)
      · intro x
        rw [he, he, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
          AlgEquiv.symm_apply_apply]
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, by rw [Function.comp_apply, hy, Equiv.apply_symm_apply]⟩

/-- The embedding over the base field factors through the embedded finite-field
building. Its finite-field factor is injective and equivariant. -/
theorem exists_embedding (e : L ≃ₐ[l] K) (he : ∀ x : L, algebraMap L K x = e x) :
    ∃ b : D.base.ReducedBuilding → D'.base.ReducedBuilding,
      (∀ x, C.equiv (Q.emb (b x)) = P.emb x) ∧ Function.Injective b ∧
      ∀ (g : rationalPoints G) x, b (g • x) = rationalExtend F l G g • b x := by
  have hmem (x : D.base.ReducedBuilding) : P.emb x ∈ Set.range (C.equiv ∘ Q.emb) := by
    rw [C.range_equiv_emb e he]
    have hx : P.emb x ∈ Set.range P.emb := Set.mem_range_self x
    rw [P.range_eq] at hx
    exact fun τ => hx (τ.restrictScalars F)
  choose b hb using hmem
  simp only [Function.comp_apply] at hb
  refine ⟨b, hb, ?_, ?_⟩
  · intro x y hxy
    exact P.injective ((hb x).symm.trans ((congrArg (C.equiv ∘ Q.emb) hxy).trans (hb y)))
  · intro g x
    apply Q.injective
    apply C.equiv.injective
    rw [hb, C.equiv_emb_smul, hb, P.equivariant, relativeRationalExtend_extend]

end UpperBuildingComparison
end UpperFieldMap

end Langlands.Geometry.Building.KPBuildingDatum

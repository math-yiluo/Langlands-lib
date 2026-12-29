import Langlands.GroupTheory.CocycleSplittingInvariants
import Langlands.Cohomology.Tate.FreeTensorCupProof

/-! # Norm isomorphism for a splitting module with lattice coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

universe u

namespace Langlands.Tate

set_option backward.isDefEq.respectTransparency false

variable {R G : Type u} [CommRing R] [Group G] [Fintype G]

/-- Given bijectivity of cup with a class, cup with its boundary is bijective
exactly when the tensor sequence has an invertible connecting map. -/
lemma tensorCup_delta_bijective_iff (S : ShortComplex (Rep.{u} R G)) (hS : S.ShortExact)
    (D : Rep.{u} R G) (hD : (S.map (MonoidalCategory.tensorRight D)).ShortExact)
    (p n : ℤ) (x : tateCohomology S.X₃ p)
    (hx : Function.Bijective (tensorCup S.X₃ D p n x)) :
    Function.Bijective (tensorCup S.X₁ D (p + 1) n (TateCohomology.δ hS p x)) ↔
      IsIso (TateCohomology.δ hD (p + n)) := by
  have key : ⇑(tensorCup S.X₁ D (p + 1) n (TateCohomology.δ hS p x)) =
      ⇑(tateDeltaTo hD (p + n) ((p + 1) + n) (by omega)) ∘ tensorCup S.X₃ D p n x :=
    funext (tensorCup_delta_first S hS D hD p n x)
  rw [key, Function.Bijective.of_comp_iff _ hx, ← ConcreteCategory.isIso_iff_bijective]
  unfold tateDeltaTo
  constructor
  · intro hi
    exact IsIso.of_isIso_comp_right (TateCohomology.δ hD (p + n))
      (tateDegreeIso _ (show (p + n) + 1 = (p + 1) + n by omega)).hom
  · intro hi
    infer_instance

end Langlands.Tate

namespace Langlands.NormalizedTwoCocycle.SplittingModule

open Tate

set_option backward.isDefEq.respectTransparency false

variable {G A : Type u} [Group G] [Fintype G] [CommGroup A] [MulDistribMulAction G A]
    (c : NormalizedTwoCocycle G A) (D : Rep.{u} Scalars.{u} G) [Module.Free Scalars.{u} D]

/-- A Tate class makes the splitting module tensored with any integral lattice
Tate acyclic for the diagonal action. -/
theorem splitting_tensor_tate_isZero
    (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass c))
    (n : ℤ) : IsZero (tateCohomology (splitting c ⊗ D) n) := by
  have hS := scalarSplit_tensorRight_shortExact (sequence c) (sequence_scalarSplitting c) D
  have hT := scalarSplit_tensorRight_shortExact (idealSequence G)
    (idealSequence_scalarSplitting (G := G)) D
  have hR (m : ℤ) : IsZero (tateCohomology (regular G ⊗ D) m) :=
    (coinducedTensor_tate_isZero (integralTrivial G) D m).of_iso
      ((tateCohomologyFunctor m).mapIso
        ((MonoidalCategory.tensorRight D).mapIso (regularIsoCoinduced G)))
  have hi (m : ℤ) : IsIso (TateCohomology.δ hS m) := by
    obtain ⟨q, rfl⟩ : ∃ q : ℤ, m = 1 + q := ⟨m - 1, by omega⟩
    have h₀ : Function.Bijective (tensorCup (integralTrivial G) D 0 q scalarUnitClass) := by
      apply TateTheorem.tensorCup_zeroClass_bijective
      exact TateTheorem.bijective_hom ((tateCohomologyFunctor q).mapIso (λ_ D).symm)
    have h₁ := (tensorCup_delta_bijective_iff _ (idealSequence_shortExact G) D hT 0 q _ h₀).mpr
      (tate_delta_isIso hT _ (hR _) (hR _))
    apply (tensorCup_delta_bijective_iff _ (sequence_shortExact c) D hS 1 q _ h₁).mp
    have h := freeTensorCup G _ D _ hc q
    rw [← scalarDoubleBoundaryClass_eq] at h
    change Function.Bijective (tensorH2Cup (sequence c).X₁ D q
      (Tate.scalarDoubleBoundaryClass (sequence c) (sequence_shortExact c)
        (idealInclusion G) (augmentation G) (idealSequence G).zero
        (idealSequence_shortExact G))) at h
    rw [tensorH2Cup, scalarDoubleBoundaryClass, Iso.hom_inv_id_apply] at h
    exact h
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
  exact tate_middle_isZero _ hS m inferInstance inferInstance

/-- The norm identifies coinvariants and invariants of the splitting module
with lattice coefficients. -/
theorem splitting_tensor_norm_bijective
    (hc : IsTateClass (coefficientRepresentation G A) (cohomologyClass c)) :
    Function.Bijective (coinvariantNorm (splitting c ⊗ D)) :=
  coinvariantNorm_bijective _ (splitting_tensor_tate_isZero c D hc (-1))
    (splitting_tensor_tate_isZero c D hc 0)

end Langlands.NormalizedTwoCocycle.SplittingModule

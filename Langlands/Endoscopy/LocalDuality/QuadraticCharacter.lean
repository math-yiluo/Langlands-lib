import Langlands.Endoscopy.LocalDuality.QuadraticKappa
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Langlands.GroupScheme.Absolute.CocharacterAveraging

/-! # The character lattice of a quadratic norm-one torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Algebra.SeparableTensor
open scoped _root_.CategoryTheory.MonObj Classical

universe u

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "U" => baseChanged F K T
local notation "Y" => cocharacterLattice U
local notation "X" => characterLattice U
local notation "cτ" => quadraticCoordinate F E K h₂ τ

private theorem splitPolynomial (x : E) : ((minpoly F x).map (algebraMap F K)).Splits := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  exact WeilGm.separable_minpoly_splits F E K x

theorem quadraticCoordinate_other {υ : E →ₐ[F] K} (h : υ ≠ τ) (y : Y) :
    quadraticCoordinate F E K h₂ υ y = -cτ y := by
  have hc := (WeilGm.separableEmbedding_card F E K (splitPolynomial F E K)).trans h₂
  have hp : ({υ, τ} : Finset (E →ₐ[F] K)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [h, hc])
  let b := WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E K (splitPolynomial F E K) y
  have hz : (∑ j, b.val j) = 0 := b.property
  rw [← hp, Finset.sum_pair h] at hz
  exact eq_neg_of_add_eq_zero_left hz

include h₂ τ in
theorem quadratic_cocharacter_action (σ : K ≃ₐ[F] K) (y : Y) :
    torusAction F K T σ y = if σ.symm.toAlgHom.comp τ = τ then y else -y := by
  apply (cτ).injective
  rw [quadraticCoordinate_action]
  split
  · next h => rw [h]
  · next h => rw [AddEquiv.map_neg, quadraticCoordinate_other F E K h₂ τ h]

/-- Evaluation on the cocharacter whose coordinate at `τ` is one. -/
def quadraticCharacterCoordinate : X ≃+ ℤ := by
  letI := WeilGm.normOne_latticePairing_isPerfPair F E K (splitPolynomial F E K)
  exact ((latticePairing U).toPerfPair.trans
    ((cτ).toIntLinearEquiv.symm.dualMap.trans
      (LinearMap.ringLmapEquivSelf ℤ ℤ ℤ))).toAddEquiv

theorem quadraticCharacterCoordinate_apply (χ : X) :
    quadraticCharacterCoordinate F E K h₂ τ χ =
      latticePairing U χ ((cτ).symm 1) := rfl

include h₂ in
/-- The inverse action on any character is determined by the fixing subgroup of `τ`. -/
theorem quadratic_character_action (σ : K ≃ₐ[F] K) (χ : X) :
    characterLattice.galoisRepresentation F K T σ⁻¹ χ =
      if σ.symm.toAlgHom.comp τ = τ then χ else -χ := by
  apply (quadraticCharacterCoordinate F E K h₂ τ).injective
  rw [quadraticCharacterCoordinate_apply, quadraticCharacterCoordinate_apply,
    ← latticePairing_galoisRepresentation_right]
  change latticePairing U χ (torusAction F K T σ ((cτ).symm 1)) = _
  rw [quadratic_cocharacter_action F E K h₂ τ]
  split
  · rfl
  · rw [map_neg, map_neg, LinearMap.neg_apply]

include h₂ in
/-- The same sign applies to the characters of any identified copy of the torus. -/
theorem quadratic_character_action_of_iso
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} (e : Z ≅ T)
    (σ : K ≃ₐ[F] K) (χ : characterLattice (baseChanged F K Z)) :
    characterLattice.galoisRepresentation F K Z σ⁻¹ χ =
      if σ.symm.toAlgHom.comp τ = τ then χ else -χ := by
  let c := characterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso e)
  apply c.injective
  have h := characterLattice.galoisRepresentation_precompose F K e.inv σ⁻¹ χ
  change characterLattice.galoisRepresentation F K T σ⁻¹ (c χ) =
    c (characterLattice.galoisRepresentation F K Z σ⁻¹ χ) at h
  rw [← h, quadratic_character_action F E K h₂ τ]
  split
  · rfl
  · rw [AddEquiv.map_neg]

end Langlands.Endoscopy.LocalDuality

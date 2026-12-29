import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.GroupScheme.Torus.WeilRestrictionRationalCharacters

/-! # The identity coordinate of an induced torus -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Langlands.Algebra.SeparableTensor GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F : Type} [Field F] [CharZero F]
local notation "Ω" => AlgebraicClosure F
variable (E : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F E]

local notation "T" => inducedTorus E
local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F Ω)) T
local notation "hs" => WeilGm.separable_minpoly_splits F E Ω
local notation "he" => embeddingEvaluationStatement F E Ω hs
local notation "eY" => WeilGm.separableEmbeddingCocharacterEquiv F E Ω hs

/-- Projection to the coordinate of the distinguished embedding of the
field of definition into the chosen algebraic closure. -/
def identityCharacter : characterLattice U :=
  (WeilGm.separableEmbeddingCharacterEquiv F E Ω hs).symm (Pi.single E.val 1)

theorem identityCharacter_pairing (ν : cocharacterLattice U) :
    latticePairing U (identityCharacter E) ν = eY ν E.val := by
  rw [WeilGm.embedding_latticePairing_eq_sum F E Ω he]
  unfold identityCharacter WeilGm.separableEmbeddingCharacterEquiv
  rw [AddEquiv.apply_symm_apply, Finset.sum_eq_single E.val]
  · rw [Pi.single_eq_same, one_mul]
    rfl
  · intro τ _ hτ
    rw [Pi.single_eq_of_ne hτ, zero_mul]
  · simp

theorem identityCocharacter_coordinate (τ : E →ₐ[F] Ω) :
    eY (identityCocharacter E) τ = if τ = E.val then 1 else 0 := by
  rw [identityCocharacter, AddEquiv.apply_symm_apply, Pi.single_apply]

theorem identityCharacter_identityCocharacter :
    latticePairing U (identityCharacter E) (identityCocharacter E) = 1 := by
  rw [identityCharacter_pairing, identityCocharacter_coordinate, ite_eq_left rfl]

theorem identityCharacter_pairing_conjugate (s : Gal(Ω/F)) :
    latticePairing U (identityCharacter E) (torusAction F Ω T s (identityCocharacter E)) =
      if s.symm.toAlgHom.comp E.val = E.val then 1 else 0 := by
  rw [identityCharacter_pairing, torusAction,
    WeilGm.separableEmbeddingCocharacterEquiv_galoisRepresentation,
    embeddingPermutationRepresentation_apply, identityCocharacter_coordinate]

theorem identityCocharacter_fixed (s : Gal(Ω/F)) (h : s.toAlgHom.comp E.val = E.val) :
    torusAction F Ω T s (identityCocharacter E) = identityCocharacter E := by
  apply (eY).injective
  rw [torusAction, WeilGm.separableEmbeddingCocharacterEquiv_galoisRepresentation]
  funext τ
  rw [embeddingPermutationRepresentation_apply, identityCocharacter_coordinate,
    identityCocharacter_coordinate]
  have heq : s.symm.toAlgHom.comp τ = E.val ↔ τ = E.val := by
    change (embeddingPermutation F E Ω s).symm τ = E.val ↔ _
    rw [Equiv.symm_apply_eq]
    exact iff_of_eq (congrArg (τ = ·) h)
  simp only [heq]

theorem identityCharacter_extend (x : rationalPoints (T).toGrp) :
    rationalCharacterEval (identityCharacter E) (rationalExtend F Ω (T).toGrp x) =
      Units.map E.val.toMonoidHom (inducedPointsEquiv E (rationalCoeffEquiv F (T).toGrp x)) := by
  refine (WeilGm.rationalCharacterEval_extend_eq_prod F E Ω he (identityCharacter E) x).trans ?_
  unfold identityCharacter WeilGm.separableEmbeddingCharacterEquiv
  rw [AddEquiv.apply_symm_apply, Finset.prod_eq_single E.val]
  · rw [Pi.single_eq_same, zpow_one]
    rfl
  · intro τ _ hτ
    rw [Pi.single_eq_of_ne hτ, zpow_zero]
  · simp

end Langlands.Endoscopy.TorusLLC

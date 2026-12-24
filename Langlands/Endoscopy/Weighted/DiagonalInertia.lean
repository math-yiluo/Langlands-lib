import Langlands.Endoscopy.Weighted.DiagonalFunctionField
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Jacobson.Ring

/-! # Inertia and arithmetic Frobenius on the diagonal cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (s : Bool) [NeZero n]

/-- No nonidentity deck transformation acts trivially modulo a proper ideal. -/
theorem deck_inertia (Q : Ideal (P.rationalPatch s)) (hQ : Q ≠ ⊤) :
    Q.inertia (rootsOfUnity n K) = ⊥ := by
  have : Nontrivial (P.rationalPatch s ⧸ Q) := Ideal.Quotient.nontrivial_iff.mpr hQ
  apply eq_bot_iff.mpr
  intro ξ hξ
  change ξ = 1
  apply P.rationalDeck_free s (R := P.rationalPatch s ⧸ Q) (Ideal.Quotient.mk Q)
  intro x
  rw [← P.deck_smul, ← P.deck_smul, one_smul, Ideal.Quotient.eq]
  exact Ideal.mem_inertia.mp hξ x

instance finiteType_deckFixed : Algebra.FiniteType k (P.deckFixed s) := by
  rw [← RingHom.finiteType_algebraMap, ← (P.fixedProject s).comp_algebraMap]
  exact RingHom.FiniteType.comp (P.finite_fixedProject s).finiteType
    (RingHom.finiteType_algebraMap.mpr inferInstance)

private theorem finite_residue (k : Type*) [Field k] [Finite k] {A : Type*} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] (p : Ideal A) [p.IsMaximal] :
    Finite p.ResidueField := by
  have : Algebra.FiniteType k p.ResidueField := .trans (S := A) inferInstance inferInstance
  have := finite_of_finite_type_of_isJacobsonRing k p.ResidueField
  exact Module.finite_of_finite k

theorem deck_ramificationIdx (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal] :
    Q.ramificationIdx (P.deckFixed s) = 1 := by
  let p := Q.under (P.deckFixed s)
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  have := finite_residue k p
  have h := Ideal.card_inertia_eq_ramificationIdxIn (G := rootsOfUnity n K) p Q
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q (rootsOfUnity n K),
    P.deck_inertia s Q Ideal.IsPrime.ne_top'] at h
  simpa using h.symm

theorem deck_unramified (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal] :
    Algebra.IsUnramifiedAt (P.deckFixed s) Q := by
  have := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := P.deckFixed s) Q
  have := finite_residue k (Q.under (P.deckFixed s))
  exact Ideal.ramificationIdx_eq_one_iff.mp (P.deck_ramificationIdx s Q)

/-- The cyclic quotient map on either chart is étale. -/
theorem deck_etale : Algebra.Etale (P.deckFixed s) (P.rationalPatch s) := by
  have : Algebra.FormallyUnramified (P.deckFixed s) (P.rationalPatch s) := by
    apply Algebra.formallyUnramified_iff_forall.mpr
    intro q
    obtain ⟨Q, hQ, hq⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    exact ((PrimeSpectrum.le_iff_specializes q ⟨Q, inferInstance⟩).mp hq).mem_open
      Algebra.isOpen_unramifiedLocus (P.deck_unramified s Q)
  have : Algebra.FinitePresentation (P.deckFixed s) (P.rationalPatch s) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem finite_deck_residue (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal] :
    Finite (P.rationalPatch s ⧸ Q) := by
  have : Algebra.FiniteType k (P.rationalPatch s) :=
    .trans (S := P.deckFixed s) inferInstance inferInstance
  have := finite_residue k Q
  exact Finite.of_injective _ Q.injective_algebraMap_quotient_residueField

/-- Arithmetic Frobenius at a closed point of the covering chart. -/
def deckFrob (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal] : rootsOfUnity n K :=
  have := P.finite_deck_residue s Q
  arithFrobAt (P.deckFixed s) (rootsOfUnity n K) Q

theorem deckFrob_spec (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal] :
    IsArithFrobAt (P.deckFixed s) (P.deckFrob s Q) Q := by
  have := P.finite_deck_residue s Q
  exact IsArithFrobAt.arithFrobAt _ _ _

theorem deckFrob_eq (Q : Ideal (P.rationalPatch s)) [Q.IsMaximal]
    {ξ : rootsOfUnity n K} (h : IsArithFrobAt (P.deckFixed s) ξ Q) : P.deckFrob s Q = ξ := by
  have h1 := (P.deckFrob_spec s Q).mul_inv_mem_inertia h
  rw [P.deck_inertia s Q Ideal.IsPrime.ne_top', Subgroup.mem_bot] at h1
  exact mul_inv_eq_one.mp h1

end Langlands.Endoscopy.Weighted.DiagonalPencil

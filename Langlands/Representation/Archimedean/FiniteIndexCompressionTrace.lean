import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.FiniteIndexUnitaryGeneration

/-! # Traces of conjugate compressions at finite index -/

noncomputable section

open Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (ρ : G →* (V →L[ℂ] V)) (C : Submodule ℂ V) [C.HasOrthogonalProjection]

/-- Conjugate `T` by `ρ(g)⁻¹` and compress the result to `C`. -/
def conjugateCompression (T : V →L[ℂ] V) (g : G) : C →L[ℂ] C :=
  (C.orthogonalProjectionOnto.comp (ρ g⁻¹)).comp (T.comp ((ρ g).comp C.subtypeL))

variable [CompleteSpace V] [CompleteSpace C]

/-- The trace of a conjugate compression equals the ambient trace after composing with
  the conjugate of the orthogonal projection. -/
theorem conjugateCompression_trace (T : V →L[ℂ] V) (hT : IsTraceClass T) (g : G) :
    IsTraceClass (conjugateCompression ρ C T g) ∧
      operatorTrace (conjugateCompression ρ C T g) =
        operatorTrace (T * (ρ g * C.starProjection * ρ g⁻¹)) := by
  obtain ⟨hC, -, htr⟩ := operatorTraceCyclicity V C T
    (C.orthogonalProjectionOnto.comp (ρ g⁻¹)) ((ρ g).comp C.subtypeL) hT
  refine ⟨by simpa only [conjugateCompression, ContinuousLinearMap.comp_assoc] using hC, ?_⟩
  simpa only [conjugateCompression, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_assoc, Submodule.starProjection] using htr

private theorem operatorTrace_sum {ι : Type*} (s : Finset ι) (A : ι → V →L[ℂ] V)
    (hA : ∀ i, IsTraceClass (A i)) :
    IsTraceClass (∑ i ∈ s, A i) ∧ operatorTrace (∑ i ∈ s, A i) = ∑ i ∈ s, operatorTrace (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, isTraceClass_zero, operatorTrace_zero, and_self]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨isTraceClass_add _ _ (hA i) ih.1, by rw [operatorTrace_add _ _ (hA i) ih.1, ih.2]⟩

omit [C.HasOrthogonalProjection] [CompleteSpace V] in
private theorem sum_conjugates_eq (H : Subgroup G) [Finite (G ⧸ H)]
    (P : V →L[ℂ] V) (hP : ∀ g ∈ H, Commute P (ρ g)) (r : G ⧸ H → G)
    (hr : ∀ q, QuotientGroup.mk (r q) = q) :
    (∑ᶠ q, ρ (r q) * P * ρ (r q)⁻¹) = finiteIndexConjugateSum ρ H P hP := by
  have h (q : G ⧸ H) : ρ (r q) * P * ρ (r q)⁻¹ = quotientConjugate ρ H P hP q := by
    rw [← quotientConjugate_mk ρ H P hP (r q), hr q]
  simp only [finiteIndexConjugateSum, h]

/-- A trace in an irreducible unitary representation is proportional to the finite sum of
  traces obtained by compressing its conjugates to a nonzero subgroup-invariant subspace.
  The scalar is independent of the operator and of the choice of coset representatives. -/
theorem exists_sum_conjugateCompression_trace_eq_smul
    (hρ : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (hirr : IsTopologicallyIrreducible ρ)
    (H : Subgroup G) [Finite (G ⧸ H)] (hC : ∀ g ∈ H, ∀ v ∈ C, ρ g v ∈ C) (hne : C ≠ ⊥) :
    ∃ c : ℂ, 1 ≤ c.re ∧ ∀ (r : G ⧸ H → G), (∀ q, QuotientGroup.mk (r q) = q) →
      ∀ (T : V →L[ℂ] V), IsTraceClass T →
        (∑ᶠ q, operatorTrace (conjugateCompression ρ C T (r q))) = c * operatorTrace T := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  obtain ⟨c, hc, hsum⟩ := exists_eq_scalar_of_finiteIndexConjugateStarProjection ρ hρ H hirr C hC hne
  refine ⟨c, hc, fun r hr T hT => ?_⟩
  let A (q : G ⧸ H) := ρ (r q) * C.starProjection * ρ (r q)⁻¹
  have hA (q : G ⧸ H) : IsTraceClass (T * A q) := isTraceClass_precomp T (A q) hT
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ q, operatorTrace (T * A q) :=
      Finset.sum_congr rfl fun q _ => (conjugateCompression_trace ρ C T hT (r q)).2
    _ = operatorTrace (∑ q, T * A q) := (operatorTrace_sum Finset.univ _ hA).2.symm
    _ = operatorTrace (T * ∑ q, A q) := by rw [Finset.mul_sum]
    _ = c * operatorTrace T := by
      have hA' : (∑ᶠ q, A q) = c • ContinuousLinearMap.id ℂ V :=
        (sum_conjugates_eq ρ H C.starProjection _ r hr).trans hsum
      rw [show (∑ q, A q) = c • ContinuousLinearMap.id ℂ V by
        simpa only [finsum_eq_sum_of_fintype] using hA']
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id] using operatorTrace_smul c T hT

end Langlands.Archimedean

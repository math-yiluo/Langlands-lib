import Langlands.Representation.Archimedean.FiniteInternalSumProjection
import Langlands.Representation.RealReductive.SubgroupIntegratedCompression

/-! # Finite-index sums of traces along bounded projections -/

noncomputable section

set_option autoImplicit false

open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.RealReductive

variable {G E V : Type*} [Group G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (ρ : G →* (V →L[ℂ] V)) (i : E →L[ℂ] V) (p : V →L[ℂ] E)
  (H : Subgroup G) [Finite (G ⧸ H)]

/-- Sum of the traces of the compressions to `E` along a section of the cosets of `H`. -/
def conjugateCompressionTraceSum (r : G ⧸ H → G) (T : V →L[ℂ] V) : ℂ :=
  ∑ᶠ q, operatorTrace (conjugateCompressionAlong ρ i p T (r q))

private theorem operatorTrace_finset_sum {ι : Type*} (s : Finset ι) (A : ι → V →L[ℂ] V)
    (hA : ∀ i, IsTraceClass (A i)) :
    IsTraceClass (∑ i ∈ s, A i) ∧ operatorTrace (∑ i ∈ s, A i) = ∑ i ∈ s, operatorTrace (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, isTraceClass_zero, operatorTrace_zero, and_self]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨isTraceClass_add _ _ (hA j) ih.1,
      by rw [operatorTrace_add _ _ (hA j) ih.1, ih.2]⟩

/-- When the conjugate sum of the retraction followed by the inclusion is scalar,
the sum of compressed traces is that scalar times the ambient trace. -/
theorem conjugateCompressionTraceSum_eq_mul
    (hp : ∀ g ∈ H, Commute (i.comp p) (ρ g)) {c : ℂ}
    (hc : finiteIndexConjugateSum ρ H (i.comp p) hp = c • ContinuousLinearMap.id ℂ V)
    (r : G ⧸ H → G) (hr : ∀ q, QuotientGroup.mk (r q) = q)
    (T : V →L[ℂ] V) (hT : IsTraceClass T) :
    conjugateCompressionTraceSum ρ i p H r T = c * operatorTrace T := by
  classical
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  let A (q : G ⧸ H) := quotientConjugate ρ H (i.comp p) hp q
  have hrA (q : G ⧸ H) : ρ (r q) * (i.comp p) * ρ (r q)⁻¹ = A q := by
    rw [← quotientConjugate_mk ρ H (i.comp p) hp (r q), hr q]
  have hA (q : G ⧸ H) : IsTraceClass (T * A q) := isTraceClass_precomp T (A q) hT
  have hsum : ∑ q, A q = c • ContinuousLinearMap.id ℂ V := by
    simpa only [A, finiteIndexConjugateSum, finsum_eq_sum_of_fintype] using hc
  rw [conjugateCompressionTraceSum, finsum_eq_sum_of_fintype]
  calc
    _ = ∑ q, operatorTrace (T * A q) := Finset.sum_congr rfl fun q _ => by
      rw [(conjugateCompressionAlong_trace ρ i p T hT (r q)).2, hrA]
    _ = operatorTrace (∑ q, T * A q) := (operatorTrace_finset_sum Finset.univ _ hA).2.symm
    _ = operatorTrace (T * ∑ q, A q) := by rw [Finset.mul_sum]
    _ = c * operatorTrace T := by
      rw [hsum]
      simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id] using operatorTrace_smul c T hT

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial V]

/-- A finite internal sum of closed subgroup-invariant subspaces in a representation
with scalar commutant has a summand whose conjugate compressions recover a fixed
nonzero multiple of every ambient trace. -/
theorem exists_internalSum_conjugateCompressionTraceSum_eq_mul
    (C : ι → Submodule ℂ V) (hclosed : ∀ j, IsClosed (C j : Set V))
    (hC : DirectSum.IsInternal C) (hstable : ∀ j g, g ∈ H → ∀ x ∈ C j, ρ g x ∈ C j)
    (hscalar : ∀ T : V →L[ℂ] V, (∀ g, Commute T (ρ g)) →
      ∃ c : ℂ, T = c • ContinuousLinearMap.id ℂ V) :
    ∃ (j : ι) (c : ℂ), c ≠ 0 ∧
      letI := (hclosed j).completeSpace_coe
      ∀ (r : G ⧸ H → G), (∀ q, QuotientGroup.mk (r q) = q) →
        ∀ (T : V →L[ℂ] V), IsTraceClass T →
          conjugateCompressionTraceSum ρ (C j).subtypeL (internalSumProjection C hclosed hC j)
            H r T = c * operatorTrace T := by
  obtain ⟨j, c, hc, hsum⟩ := exists_nonzero_smul_of_internalSum ρ H C hclosed hC hstable hscalar
  let := (hclosed j).completeSpace_coe
  exact ⟨j, c, hc, conjugateCompressionTraceSum_eq_mul ρ (C j).subtypeL _ H
    (internalSumProjection_commute C hclosed hC ρ H hstable j) hsum⟩

end Langlands.RealReductive

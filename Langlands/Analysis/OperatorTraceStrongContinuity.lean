import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

noncomputable section

open Filter
open scoped Topology

namespace Langlands.Analysis.OperatorIdeals

universe u v

/-- Strong operator convergence means convergence on every vector of the domain. -/
def StronglyTendsTo {X Y α : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (A : α → X →L[ℂ] Y)
    (l : Filter α) (A₀ : X →L[ℂ] Y) : Prop :=
  ∀ x, Tendsto (fun n => A n x) l (𝓝 (A₀ x))

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Trace pairing with a fixed trace-class operator is continuous along an eventually
norm-bounded family of operators converging strongly. -/
theorem operatorTrace_comp_tendsto_of_strong {α : Type v} {l : Filter α}
    {A : α → H →L[ℂ] H} {A₀ : H →L[ℂ] H} (B : H →L[ℂ] H) (hB : IsTraceClass B)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᶠ n in l, ‖A n‖ ≤ M)
    (hstrong : StronglyTendsTo A l A₀) :
    Tendsto (fun n => operatorTrace ((A n).comp B)) l (𝓝 (operatorTrace (A₀.comp B))) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := traceClassFactorization H B hB
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have hs (T : H →L[ℂ] H) (hT : IsHilbertSchmidt T) :
      Summable (fun i => ‖T (b i)‖ ^ 2) := by
    obtain ⟨κ, d, hd⟩ := hT
    exact (hilbertSchmidtBasisIndependence H H κ ι T d b).1.mp hd
  let diagonal (C : H →L[ℂ] H) (i : ι) := inner ℂ (Y.adjoint (b i)) (C (X (b i)))
  have htrace (C : H →L[ℂ] H) :
      operatorTrace (C.comp (X.comp Y)) = ∑' i, diagonal C i := by
    have hCX := isHilbertSchmidt_postcomp X C hX
    have hcyc := hilbertSchmidtProductTrace H H ι ι (C.comp X) Y b b hCX hY
    have hcomp := hilbertSchmidtProductTraceClass H H Y (C.comp X) hY hCX
    change operatorTrace ((C.comp X).comp Y) = _
    rw [(operatorTraceBasis H _ ι b hcomp).2, ← hcyc.2.2]
    simp only [traceIn, diagonal, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply]
  have hsum : Summable (fun i => M * (‖Y.adjoint (b i)‖ ^ 2 + ‖X (b i)‖ ^ 2)) :=
    ((hs _ (isHilbertSchmidt_adjoint Y hY)).add (hs X hX)).mul_left M
  have hconv : Tendsto (fun n => ∑' i, diagonal (A n) i) l (𝓝 (∑' i, diagonal A₀ i)) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun i => ?_) ?_
    · exact tendsto_const_nhds.inner (hstrong (X (b i)))
    · filter_upwards [hbound] with n hn i
      calc
        ‖diagonal (A n) i‖ ≤ ‖Y.adjoint (b i)‖ * ‖A n (X (b i))‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖Y.adjoint (b i)‖ * (M * ‖X (b i)‖) :=
          mul_le_mul_of_nonneg_left
            (((A n).le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
            (norm_nonneg _)
        _ = M * (‖Y.adjoint (b i)‖ * ‖X (b i)‖) := mul_left_comm _ _ _
        _ ≤ M * (‖Y.adjoint (b i)‖ ^ 2 + ‖X (b i)‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hM
          nlinarith [sq_nonneg (‖Y.adjoint (b i)‖ - ‖X (b i)‖),
            sq_nonneg ‖Y.adjoint (b i)‖, sq_nonneg ‖X (b i)‖]
  simpa only [htrace] using hconv

end Langlands.Analysis.OperatorIdeals

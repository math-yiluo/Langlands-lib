import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.TraceClassKernelDiagonalProof

/-! # Summability and square integrals for kernel expansions -/

noncomputable section

open MeasureTheory Filter
open scoped ComplexConjugate

namespace Langlands.Analysis.OperatorIdeals

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

namespace KernelDiagonal

open private ae_summable_norm from Langlands.Analysis.TraceClassKernelDiagonalCore

variable {E : Type*} [NormedAddCommGroup E] {f : ι → X → E} [Countable ι]

/-- Summable integrals of the norms imply pointwise absolute summability almost everywhere. -/
lemma ae_summable_norm_of_summable_integral_norm (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ x, ‖f i x‖ ∂μ) : ∀ᵐ x ∂μ, Summable fun i => ‖f i x‖ :=
  ae_summable_norm hf hs

end KernelDiagonal

/-- The square of the norm in Hilbert-valued `L²` is the integral of the squared pointwise norm. -/
lemma integral_sq_norm_L2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner f f)]
  simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

open private integral_square_eq_tsum from Langlands.Analysis.TraceClassKernelDiagonalProof

/-- A rank-one expansion computes the integral of the scalar kernel over a measurable square. -/
lemma integral_square_eq_tsum_of_expansion [SigmaFinite μ] {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {K : X → X → ℂ} {a b : ι → Lp ℂ 2 μ}
    (hK : MemLp (Function.uncurry K) 2 (μ.prod μ))
    (hTK : ∀ φ : Lp ℂ 2 μ, (T φ : X → ℂ) =ᵐ[μ] fun x => ∫ y, K x y * φ y ∂μ)
    (hT : ∀ φ : Lp ℂ 2 μ, HasSum (fun i => inner ℂ (b i) φ • a i) (T φ))
    {A : Set X} (hA : MeasurableSet A) (hμA : μ A ≠ ⊤) :
    ∫ p in A ×ˢ A, Function.uncurry K p ∂(μ.prod μ) =
      ∑' i, (∫ y in A, a i y ∂μ) * conj (∫ y in A, b i y ∂μ) :=
  integral_square_eq_tsum hK hTK hT hA hμA

end Langlands.Analysis.OperatorIdeals

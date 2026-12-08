import Langlands.Representation.RealReductive.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Analyticity of real polynomial functions along analytic maps -/

set_option autoImplicit false

namespace Langlands.RealReductive

/-- A real polynomial function on a finite-dimensional real vector space is analytic
along every analytic map into that space. -/
theorem analyticOnNhd_comp_of_mem_polynomialFunctions
    {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {s : Set E} {f : E → A} (hf : AnalyticOnNhd ℝ f s)
    {p : A → ℝ} (hp : p ∈ polynomialFunctions A) :
    AnalyticOnNhd ℝ (fun x => p (f x)) s := by
  induction hp using Algebra.adjoin_induction with
  | mem q hq =>
    obtain ⟨ℓ, rfl⟩ := hq
    exact (ℓ.toContinuousLinearMap.analyticOnNhd _).comp hf (Set.mapsTo_univ _ _)
  | algebraMap c => exact analyticOnNhd_const
  | add q r _ _ hq hr => exact hq.add hr
  | mul q r _ _ hq hr => exact hq.mul hr

end Langlands.RealReductive

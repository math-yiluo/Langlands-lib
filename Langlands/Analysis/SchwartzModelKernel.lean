import Langlands.Analysis.SmoothHilbertSchmidtFamily
import Langlands.Analysis.OperatorKernelEstimate

/-! # Rapid decay of Hilbert–Schmidt norms in a compact model -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth tests on the fibre, parametrized by the spectral variable and two
compact model coordinates. Every derivative in the fibre variable has uniform
rapid decay in the spectral parameter. -/
structure SchwartzModelKernel (X E : Type*) [TopologicalSpace X] [NormedAddCommGroup E]
    (K : Set V) where
  f : E → X × X → V → ℂ
  joint : Continuous (fun t : (E × (X × X)) × V => f t.1.1 t.1.2 t.2)
  smooth : ∀ ξ a, ContDiff ℝ ∞ (f ξ a)
  support : ∀ ξ a v, v ∉ K → f ξ a v = 0
  decay : ∀ q k : ℕ, ∃ C : ℝ, ∀ ξ a v,
    (1 + ‖ξ‖) ^ q * ‖iteratedFDeriv ℝ k (f ξ a) v‖ ≤ C

namespace SchwartzModelKernel

variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] {K : Set V}
  (T : SchwartzModelKernel X E K)

/-- Polynomial weighting gives a bounded family of tests. -/
def weighted (q : ℕ) : BoundedSmoothTests (E × (X × X)) K where
  f t v := (((1 + ‖t.1‖) ^ q : ℝ) : ℂ) • T.f t.1 t.2 v
  support t v hv := by simp [T.support _ _ v hv]
  smooth t := (T.smooth t.1 t.2).const_smul _
  bounded k := by
    obtain ⟨C,hC⟩ := T.decay q k
    refine ⟨C,fun t v => ?_⟩
    change ‖iteratedFDeriv ℝ k (fun w => (((1 + ‖t.1‖) ^ q : ℝ) : ℂ) • T.f t.1 t.2 w) v‖ ≤ C
    rw [iteratedFDeriv_const_smul_apply' ((T.smooth t.1 t.2).of_le (by simp)).contDiffAt,
      norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact hC t.1 t.2 v

variable [CompactSpace K] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (ρ : C(K,ℂ) →L[ℂ] H →L[ℂ] H)

/-- Continuous family of integral kernels after applying the fibre representation. -/
def kernel : C(E,C(X × X,H →L[ℂ] H)) :=
  ContinuousMap.curry <| ((⟨ρ,ρ.continuous⟩ : C(C(K,ℂ),H →L[ℂ] H)).comp
    (ContinuousMap.curry (⟨fun t : (E × (X × X)) × K => T.f t.1.1 t.1.2 t.2,
      T.joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
      C((E × (X × X)) × K, ℂ))))

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopologyEither X H] (ν : Measure X) [IsProbabilityMeasure ν]

/-- The induced operator on the full compact model. -/
def operator : C(E, Lp H 2 ν →L[ℂ] Lp H 2 ν) :=
  ⟨fun ξ => continuousOperatorKernelCLM ν (T.kernel ρ ξ),
    (continuousOperatorKernelCLM ν).continuous.comp (T.kernel ρ).continuous⟩

/-- An individual smoothing hypothesis on the fibre implies uniform rapid
Hilbert–Schmidt decay in the ambient compact model. -/
theorem rapid (hρ : ∀ f : V → ℂ, ∀ hf : ContDiff ℝ ∞ f, (∀ x, x ∉ K → f x = 0) →
      IsHilbertSchmidt (ρ ⟨fun x => f x, hf.continuous.comp continuous_subtype_val⟩))
    {κ : Type*} (d : HilbertBasis κ ℂ (Lp H 2 ν)) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ, IsHilbertSchmidt (T.operator ρ ν ξ) ∧
      hilbertSchmidtNormIn d (T.operator ρ ν ξ) ≤ C * (1 + ‖ξ‖) ^ (-(q : ℝ)) := by
  obtain ⟨ι,b,_⟩ := exists_hilbertBasis ℂ H
  obtain ⟨C,hC,hb⟩ := (T.weighted q).uniform ρ hρ b
  refine ⟨C,hC,fun ξ => ?_⟩
  rw [Real.rpow_neg (by positivity),Real.rpow_natCast,← div_eq_mul_inv]
  apply continuousOperatorKernel_hilbertSchmidt_le ν b d (T.kernel ρ ξ) (by positivity)
  intro x y s
  have h := hb (ξ,x,y) s
  have he : (T.weighted q).restrict (ξ,x,y) = (((1 + ‖ξ‖) ^ q : ℝ) : ℂ) •
      (⟨fun v => T.f ξ (x,y) v, (T.smooth ξ (x,y)).continuous.comp continuous_subtype_val⟩ :
        C(K,ℂ)) := rfl
  rw [he,map_smul] at h
  change ∑ i ∈ s, ‖((((1 + ‖ξ‖) ^ q : ℝ) : ℂ) • T.kernel ρ ξ (x,y)).adjoint (b i)‖ ^ 2 ≤ C ^ 2 at h
  simp only [map_smulₛₗ,smul_apply,norm_smul,RCLike.norm_conj,
    Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ (1 + ‖ξ‖) ^ q by positivity),
    mul_pow,← Finset.mul_sum] at h
  rw [div_pow,le_div_iff₀ (by positivity),mul_comm]
  exact h

end SchwartzModelKernel
end Langlands.Analysis.OperatorIdeals

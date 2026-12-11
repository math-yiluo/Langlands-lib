import Langlands.Analysis.HolomorphicPolydiscVectorTaylor
import Langlands.Analysis.HolomorphicSystemLogPolynomials
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Absolutely summable exponential-polynomial series of logarithmic systems -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Taylor term with multi-index `n` in one logarithmic block. Its exponential weight
is the base weight plus the natural multi-index, and its coefficient is a finite sum of
products of binomial polynomials in the logarithmic coordinates. -/
def logarithmicSeriesTerm (μ : ι → ℂ) (d : ι → ℕ) (c : (ι → ℕ) → (ι → ℕ) → E)
    (n : ι → ℕ) (w : ι → ℂ) : E :=
  Complex.exp (∑ i, (μ i + (n i : ℂ)) * w i) •
    ∑ k ∈ Fintype.piFinset (fun i => Finset.range (d i)),
      (∏ i, Ring.choose (logarithmicPeriodParameter w i) (k i)) • c k n

/-- The solution is an absolutely summable series with weights supported in finitely
many shifts of the nonnegative integer multi-indices. -/
def HasAbsoluteLogarithmicSeries (r : ι → ℝ) (F : logarithmicDomain r → E) : Prop :=
  ∃ (s : Finset (ι → ℂ)) (μ : s → ι → ℂ) (d : s → ι → ℕ)
    (c : s → (ι → ℕ) → (ι → ℕ) → E),
    ∀ w (hw : w ∈ logarithmicDomain r),
      HasSum (fun p : s × (ι → ℕ) => logarithmicSeriesTerm (μ p.1) (d p.1) (c p.1) p.2 w)
          (F ⟨w, hw⟩) ∧
        Summable (fun p : s × (ι → ℕ) =>
          ‖logarithmicSeriesTerm (μ p.1) (d p.1) (c p.1) p.2 w‖)

omit [DecidableEq ι] in
private theorem exp_add_natWeight (μ : ι → ℂ) (n : ι → ℕ) (w : ι → ℂ) :
    Complex.exp (∑ i, (μ i + (n i : ℂ)) * w i) =
      Complex.exp (∑ i, μ i * w i) * ∏ i, coordinateExp w i ^ n i := by
  simp only [add_mul, Finset.sum_add_distrib, Complex.exp_add, Complex.exp_sum,
    coordinateExp, Complex.exp_nat_mul]

/-- Taylor-expand the holomorphic amplitudes in one exponential-polynomial block. -/
theorem HasLogarithmicExponentialPolynomialForm.exists_absoluteSeries [FiniteDimensional ℂ E]
    {r : ι → ℝ} {μ : ι → ℂ} {F : logarithmicDomain r → E}
    (h : HasLogarithmicExponentialPolynomialForm r μ F) :
    ∃ (d : ι → ℕ) (c : (ι → ℕ) → (ι → ℕ) → E),
      ∀ w (hw : w ∈ logarithmicDomain r),
        HasSum (fun n => logarithmicSeriesTerm μ d c n w) (F ⟨w, hw⟩) ∧
          Summable (fun n => ‖logarithmicSeriesTerm μ d c n w‖) := by
  obtain ⟨d, Q, hQ, hF⟩ := h
  have hTaylor (k : ι → ℕ) : HasAbsolutePolydiscTaylorSeries (fun i => Real.exp (r i)) (Q k) :=
    hasAbsolutePolydiscTaylorSeries (fun i => Real.exp_pos (r i)) (hQ k)
  choose c hc using hTaylor
  refine ⟨d, c, fun w hw => ?_⟩
  have hz (i : ι) : ‖coordinateExp w i‖ < Real.exp (r i) :=
    (mapsTo_coordinateExp r hw i).2
  let e := Complex.exp (∑ i, μ i * w i)
  let p (k : ι → ℕ) := ∏ i, Ring.choose (logarithmicPeriodParameter w i) (k i)
  let t (k n : ι → ℕ) := e • p k • (∏ i, coordinateExp w i ^ n i) • c k n
  let s := Fintype.piFinset (fun i => Finset.range (d i))
  have hterm (n : ι → ℕ) : logarithmicSeriesTerm μ d c n w = ∑ k ∈ s, t k n := by
    simp only [logarithmicSeriesTerm, exp_add_natWeight, s, e, p, t, Finset.smul_sum, smul_smul,
      mul_assoc]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (∏ i, coordinateExp w i ^ n i)]
  have hsum (k : ι → ℕ) : HasSum (t k) (e • p k • Q k (coordinateExp w)) :=
    (((hc k (coordinateExp w) hz).1.const_smul (p k)).const_smul e)
  have habs (k : ι → ℕ) : Summable fun n => ‖t k n‖ := by
    simpa only [t, norm_smul] using
      (((hc k (coordinateExp w) hz).2.mul_left ‖p k‖).mul_left ‖e‖)
  refine ⟨?_, ?_⟩
  · rw [hF w hw, Finset.smul_sum]
    simp only [hterm]
    exact hasSum_sum (s := s) (fun k _ => hsum k)
  · simp only [hterm]
    exact (summable_sum (s := s) fun k _ => habs k).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]

local instance absoluteSeriesSolutionAddCommGroup
    (A : ι → (ι → ℂ) → E →L[ℂ] E) (r : ι → ℝ) :
    AddCommGroup (logarithmicSystemSolutionSpace A r) :=
  Submodule.addCommGroup _

private theorem hasAbsoluteLogarithmicSeries_of_jointBlocks
    (A : ι → (ι → ℂ) → E →L[ℂ] E) {r : ι → ℝ}
    (hA : ∀ i, ContinuousOn (A i) (puncturedPolydisc r))
    (hform : ∀ (χ : ι → ℂ), logarithmicSystemJointBlock A r χ ≠ ⊥ →
      ∀ f : logarithmicSystemJointBlock A r χ,
        HasLogarithmicMonodromyNormalForm r χ (f.val : logarithmicDomain r → E))
    (F : logarithmicSystemSolutionSpace A r) :
    HasAbsoluteLogarithmicSeries r (F : logarithmicDomain r → E) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℂ E
  let : FiniteDimensional ℂ (logarithmicSystemSolutionSpace A r) :=
    finiteDimensional_logarithmicSystemSolutions A r hA
  obtain ⟨f, hf, hF⟩ := exists_logarithmicSystemJointBlock_decomposition A r F
  have hblock (χ : f.support) :
      ∃ (μ : ι → ℂ) (d : ι → ℕ) (c : (ι → ℕ) → (ι → ℕ) → E),
        ∀ w (hw : w ∈ logarithmicDomain r),
          HasSum (fun n => logarithmicSeriesTerm μ d c n w)
              ((f χ : logarithmicDomain r → E) ⟨w, hw⟩) ∧
            Summable (fun n => ‖logarithmicSeriesTerm μ d c n w‖) := by
    have hne : logarithmicSystemJointBlock A r χ ≠ ⊥ := by
      intro hz
      apply Finsupp.mem_support_iff.mp χ.property
      simpa only [hz, Submodule.mem_bot] using hf χ
    obtain ⟨μ, hμ⟩ := (hform χ hne ⟨f χ, hf χ⟩).exists_exponentialPolynomialForm
    exact ⟨μ, hμ.exists_absoluteSeries⟩
  choose μ d c h using hblock
  refine ⟨f.support, μ, d, c, fun w hw => ?_⟩
  let term (p : f.support × (ι → ℕ)) := logarithmicSeriesTerm (μ p.1) (d p.1) (c p.1) p.2 w
  have habs : Summable fun p => ‖term p‖ :=
    (summable_prod_of_nonneg fun p => norm_nonneg (term p)).2
      ⟨fun χ => (h χ w hw).2, (hasSum_fintype _).summable⟩
  have hsum := habs.of_norm.hasSum
  have hfiber := hsum.prod_fiberwise (fun χ => (h χ w hw).1)
  let ev : logarithmicSystemSolutionSpace A r →ₗ[ℂ] E :=
    (LinearMap.proj ⟨w, hw⟩).comp (logarithmicSystemSolutionSpace A r).subtype
  have hev : (∑ χ : f.support, ev (f χ)) = ev F := by
    rw [← hF, Finsupp.sum, map_sum]
    exact Finset.sum_coe_sort f.support (fun χ => ev (f χ))
  have htotal : HasSum (fun χ : f.support => ev (f χ)) (ev F) :=
    hev ▸ hasSum_fintype _
  have heq : ∑' p, term p = ev F := hfiber.unique htotal
  refine ⟨?_, habs⟩
  change HasSum term (ev F)
  rw [← heq]
  exact hsum

/-- A solution of a bounded periodic logarithmic system has an absolutely summable
exponential-polynomial series on the logarithmic half-planes. -/
theorem hasAbsoluteLogarithmicSeries_of_solution
    (A : ι → (ι → ℂ) → E →L[ℂ] E) {r : ι → ℝ} (hr : ∀ i, r i ≤ 0) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ i, ContinuousOn (A i) (puncturedPolydisc r))
    (hb : ∀ z ∈ puncturedPolydisc r, ∀ i, ‖A i z‖ ≤ M)
    (F : logarithmicSystemSolutionSpace A r) :
    HasAbsoluteLogarithmicSeries r (F : logarithmicDomain r → E) :=
  hasAbsoluteLogarithmicSeries_of_jointBlocks A hA
    (fun _ hχ f => hasLogarithmicMonodromyNormalForm_of_mem_jointBlock hr hM hA hb hχ f) F

/-- Coefficients continuous on the full polydisc give an absolutely summable
exponential-polynomial series on the entire logarithmic domain. -/
theorem hasAbsoluteLogarithmicSeries_on_polydisc_of_solution
    (A : ι → (ι → ℂ) → E →L[ℂ] E) {r : ι → ℝ} (hr : ∀ i, r i ≤ 0)
    (hA : ∀ i, ContinuousOn (A i) (logarithmicPolydisc r))
    (F : logarithmicSystemSolutionSpace A r) :
    HasAbsoluteLogarithmicSeries r (F : logarithmicDomain r → E) :=
  hasAbsoluteLogarithmicSeries_of_jointBlocks A (fun i => (hA i).mono fun _ hz j => (hz j).2)
    (fun _ hχ f => hasLogarithmicMonodromyNormalForm_of_mem_jointBlock_on_polydisc hr hA hχ f) F

end Langlands.Analysis

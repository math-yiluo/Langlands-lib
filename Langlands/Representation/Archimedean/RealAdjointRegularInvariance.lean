import Langlands.Representation.Archimedean.RealAdjointRegularDensity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Invariance across the adjoint discriminant locus -/

noncomputable section

open Filter LieAlgebra Module MeasureTheory NormedSpace Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Algebra Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 50] realLieAlgebraNorm realLieAlgebraNormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- Smooth invariant cutoff supported where the discriminant squared is at least
`1 / n` for positive `n`. -/
def realAdjointRegularCutoff (n : ℕ) (y : L) : ℝ :=
  Real.smoothTransition ((n : ℝ) * (realAdjointDiscriminant y) ^ 2 - 1)

private theorem smooth_real_mv_eval {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℝ) :
    ContDiff ℝ ∞ (fun x : σ → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ (fun _ : σ => ℝ) i)

theorem contDiff_realAdjointRegularCutoff (n : ℕ) :
    ContDiff ℝ ∞ (realAdjointRegularCutoff n : L → ℝ) := by
  let b := Module.finBasis ℝ L
  have h (P : MvPolynomial (Fin (finrank ℝ L)) ℝ) :
      ContDiff ℝ ∞ (fun x : L => MvPolynomial.eval (b.repr x) P) :=
    (smooth_real_mv_eval P).comp b.equivFun.toContinuousLinearEquiv.contDiff
  have hd : ContDiff ℝ ∞ (fun y : L => realAdjointDiscriminant y ^ 2) := by
    convert (h (adjointCharacteristicCoefficient b (LieAlgebra.rank ℝ L))).pow 2 using 1
    funext y
    rw [realAdjointDiscriminant, sq_abs, eval_adjointCharacteristicCoefficient]
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.mul hd).sub contDiff_const)

theorem tsupport_realAdjointRegularCutoff_subset (n : ℕ) :
    tsupport (realAdjointRegularCutoff n : L → ℝ) ⊆ realAdjointRegularSet L := by
  have hc : Continuous (fun y : L => (n : ℝ) * realAdjointDiscriminant y ^ 2) :=
    continuous_const.mul (continuous_realAdjointDiscriminant.pow 2)
  refine Subset.trans (closure_minimal ?_ (isClosed_le (continuous_const (y := (1 : ℝ))) hc)) ?_
  · intro y hy
    exact le_of_not_gt fun h => hy (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  · intro y hy
    apply (realAdjointDiscriminant_ne_zero_iff y).mp
    intro he
    change 1 ≤ (n : ℝ) * realAdjointDiscriminant y ^ 2 at hy
    norm_num [he] at hy

theorem eventually_realAdjointRegularCutoff_eq_one {y : L} (hy : y ∈ realAdjointRegularSet L) :
    ∀ᶠ n in atTop, realAdjointRegularCutoff n y = 1 := by
  have hp := sq_pos_of_ne_zero ((realAdjointDiscriminant_ne_zero_iff y).mpr hy)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2 / realAdjointDiscriminant y ^ 2))] with n hn
  apply Real.smoothTransition.one_of_one_le
  linarith [(div_le_iff₀ hp).mp hn]

private local instance : CompleteSpace L := FiniteDimensional.complete ℝ L

theorem fderiv_lie_eq_zero_of_lieEquiv_invariant {w : L → ℝ} (hw : Differentiable ℝ w)
    (hinv : ∀ (e : L ≃ₗ⁅ℝ⁆ L) (y : L), w (e y) = w y) (a y : L) :
    fderiv ℝ w y (continuousRealLieAdjoint a y) = 0 := by
  let M := continuousRealLieAdjoint a
  let g (t : ℝ) := exp (t • M) y
  have hg : HasDerivAt g (M y) 0 := by
    have he : HasDerivAt (fun t : ℝ => exp (t • M)) M 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) M 0
    exact (ContinuousLinearMap.apply ℝ L y).hasFDerivAt.comp_hasDerivAt 0 he
  have heq : w ∘ g = fun _ => w y := by
    funext t
    have h := hinv (realAdjointParameterLieEquiv (fun _ : Fin 1 => a) (fun _ => t)) y
    rw [realAdjointParameterLieEquiv_apply, adjointParameterProduct, adjointParameterProduct,
      mul_one] at h
    exact h
  have h := (hw (g 0)).hasFDerivAt.comp_hasDerivAt 0 hg
  rw [heq, show g 0 = y by simp [g]] at h
  exact h.unique (hasDerivAt_const _ _)

variable {A : Opens L}

/-- Cutting off in the discriminant commutes with the adjoint field on tests. -/
theorem vectorFieldDivergenceTest_realAdjointRegularCutoff (a : L) (n : ℕ) (f : 𝓓(A, ℝ)) :
    vectorFieldDivergenceTest (continuousRealLieAdjoint a).contDiff.contDiffOn
      (localScalarMultiplierCLM (contDiff_realAdjointRegularCutoff n).contDiffOn f) =
    localScalarMultiplierCLM (contDiff_realAdjointRegularCutoff n).contDiffOn
      (vectorFieldDivergenceTest (continuousRealLieAdjoint a).contDiff.contDiffOn f) := by
  have hd : Differentiable ℝ (realAdjointRegularCutoff n : L → ℝ) :=
    (contDiff_realAdjointRegularCutoff n).differentiable (by simp)
  have hz := fderiv_lie_eq_zero_of_lieEquiv_invariant hd
    (fun e y => by simp only [realAdjointRegularCutoff, realAdjointDiscriminant_lieEquiv]) a
  have hcoe : (localScalarMultiplierCLM (contDiff_realAdjointRegularCutoff n).contDiffOn f : L → ℝ) =
      fun y => f y * realAdjointRegularCutoff n y := funext (localScalarMultiplierCLM_apply _ f)
  ext x
  have hmul := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.mul
    (hd x).hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y * realAdjointRegularCutoff n y) x = _ at hmul
  rw [vectorFieldDivergenceTest_apply, localScalarMultiplierCLM_apply,
    localScalarMultiplierCLM_apply, vectorFieldDivergenceTest_apply, hcoe, hmul]
  simp only [add_apply, smul_apply, smul_eq_mul, hz]
  ring

variable [MeasurableSpace L] [BorelSpace L] {μ : Measure L} {v : L → ℂ}

/-- Convergence on each test for an integrable density extended by zero. -/
theorem tendsto_ofFun_realAdjointRegularCutoff (hi : LocallyIntegrableOn v A μ)
    (hz : ∀ y ∉ realAdjointRegularSet L, v y = 0) (f : 𝓓(A, ℝ)) :
    Tendsto (fun n => Distribution.ofFun A v μ ⊤
      (localScalarMultiplierCLM (contDiff_realAdjointRegularCutoff n).contDiffOn f))
      atTop (𝓝 (Distribution.ofFun A v μ ⊤ f)) := by
  let g (n : ℕ) := localScalarMultiplierCLM (contDiff_realAdjointRegularCutoff n).contDiffOn f
  have hg (n : ℕ) (x : L) : g n x = f x * realAdjointRegularCutoff n x :=
    localScalarMultiplierCLM_apply _ _ _
  simp only [Distribution.ofFun_apply hi]
  refine tendsto_integral_of_dominated_convergence (F := fun n x => g n x • v x)
    (fun x => ‖f x • v x‖) (fun n => ((g n).integrable_smul hi).aestronglyMeasurable)
    (f.integrable_smul hi).norm (fun n => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_)
  · rw [hg, norm_smul, norm_smul, norm_mul]
    have hb : ‖realAdjointRegularCutoff n x‖ ≤ 1 := by
      rw [realAdjointRegularCutoff, Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) hb) (norm_nonneg _)
  · by_cases hx : x ∈ realAdjointRegularSet L
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_realAdjointRegularCutoff_eq_one hx] with n hn
      rw [hg, hn, mul_one]
    · simp [hz x hx]

/-- The extension of a locally integrable regular density inherits infinitesimal
invariance from agreement with an invariant distribution on regular tests. -/
theorem isInvariantUnderLinearFields_of_regularRestriction
    {T : 𝓓'(A, ℂ)} (hT : IsInvariantUnderLinearFields continuousRealLieAdjoint T)
    (hi : LocallyIntegrableOn v A μ) (hz : ∀ y ∉ realAdjointRegularSet L, v y = 0)
    (hreg : ∀ f : 𝓓(A, ℝ), tsupport (f : L → ℝ) ⊆ realAdjointRegularSet L →
      T f = ∫ y, (f y : ℂ) * v y ∂μ) :
    IsInvariantUnderLinearFields continuousRealLieAdjoint (Distribution.ofFun A v μ ⊤) := by
  intro a
  apply DFunLike.ext
  intro f
  let P : 𝓓(A, ℝ) →L[ℝ] 𝓓(A, ℝ) :=
    vectorFieldDivergenceTest (continuousRealLieAdjoint a).contDiff.contDiffOn
  change Distribution.ofFun A v μ ⊤ (P f) = 0
  refine tendsto_nhds_unique (tendsto_ofFun_realAdjointRegularCutoff hi hz (P f))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  let M : 𝓓(A, ℝ) →L[ℝ] 𝓓(A, ℝ) :=
    localScalarMultiplierCLM (contDiff_realAdjointRegularCutoff n).contDiffOn
  have hs : tsupport (M (P f)) ⊆ realAdjointRegularSet L := by
    have he : (M (P f) : L → ℝ) = fun y => P f y * realAdjointRegularCutoff n y :=
      funext (localScalarMultiplierCLM_apply _ _)
    rw [he]
    exact tsupport_mul_subset_right.trans (tsupport_realAdjointRegularCutoff_subset n)
  have he : T (M (P f)) = Distribution.ofFun A v μ ⊤ (M (P f)) := by
    simp only [hreg _ hs, Distribution.ofFun_apply hi, Complex.real_smul]
  have hc : P (M f) = M (P f) := vectorFieldDivergenceTest_realAdjointRegularCutoff a n f
  change 0 = Distribution.ofFun A v μ ⊤ (M (P f))
  rw [← he, ← hc]
  exact (DFunLike.congr_fun (hT a) (M f)).symm

end Langlands.Archimedean

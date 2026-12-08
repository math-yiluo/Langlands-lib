import Langlands.Representation.RealReductive.UnitaryRegularOrbital
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Regular unitary orbital integrals on the diagonal torus

The Weil formula identifies a regular orbital integral times its centralizer mass
with a group integral. The group integral is smooth on open sets of regular angles
by locally uniform compact support and differentiation under the integral.
-/

open Filter MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped ContDiff Matrix.Norms.Elementwise

namespace Langlands.RealReductive

noncomputable section

section CompactIntegral

variable {X E B W : Type*} [TopologicalSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {K : Set X}
  {a : X → B} {F : B × E → W}

omit [ProperSpace E] in
private theorem contDiff_partialFDeriv (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun z : B × E => fderiv ℝ (fun y => F (z.1, y)) z.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (z : B × E) y => F (z.1, y))) :=
    hF.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

private theorem hasFDerivAt_setIntegral_comp (hK : IsCompact K) (ha : Continuous a)
    (hF : ContDiff ℝ ∞ F) (x : E) :
    HasFDerivAt (fun y => ∫ g in K, F (a g, y) ∂μ)
      (∫ g in K, fderiv ℝ (fun y => F (a g, y)) x ∂μ) x := by
  let D (z : B × E) := fderiv ℝ (fun y => F (z.1, y)) z.2
  have hD : Continuous D := (contDiff_partialFDeriv hF).continuous
  have hFint (y : E) : IntegrableOn (fun g => F (a g, y)) K μ :=
    (hF.continuous.comp (ha.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have hDint : IntegrableOn (fun g => D (a g, x)) K μ :=
    (hD.comp (ha.prodMk continuous_const)).continuousOn.integrableOn_compact hK
  have hDjoint : Continuous (fun z : X × E => D (a z.1, z.2)) :=
    hD.comp ((ha.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨R, hR⟩ :=
    (hK.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn hDjoint.continuousOn
  have hRint : IntegrableOn (fun _ : X => R) K μ :=
    continuousOn_const.integrableOn_compact hK
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y g => D (a g, y))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hFint y).aestronglyMeasurable) (hFint x)
    hDint.aestronglyMeasurable ?_ hRint ?_
  · exact (ae_restrict_mem hK.measurableSet).mono fun g hg y hy =>
      hR (g, y) ⟨hg, Metric.ball_subset_closedBall hy⟩
  · refine Eventually.of_forall fun g y _ => ?_
    exact ((hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt

private theorem contDiff_setIntegral_comp [FiniteDimensional ℝ E]
    (hK : IsCompact K) (ha : Continuous a)
    (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun y => ∫ g in K, F (a g, y) ∂μ) := by
  rw [contDiff_infty]
  intro r
  induction r generalizing F with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun y =>
      (hasFDerivAt_setIntegral_comp (μ := μ) hK ha hF y).continuousAt)
  | succ r ih =>
    have hD (y : E) := hasFDerivAt_setIntegral_comp (μ := μ) hK ha hF y
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => (hD y).differentiableAt, by simp, fun v => ?_⟩
    have hF' := contDiff_partialFDeriv hF
    have heq : (fun y => fderiv ℝ (fun x => ∫ g in K, F (a g, x) ∂μ) y v) =
        (fun y => ∫ g in K, fderiv ℝ (fun x => F (a g, x)) y v ∂μ) := by
      funext y
      rw [(hD y).fderiv]
      apply ContinuousLinearMap.integral_apply
      exact (hF'.continuous.comp (ha.prodMk continuous_const)).continuousOn.integrableOn_compact hK
    rw [heq]
    exact ih (hF'.clm_apply contDiff_const)

end CompactIntegral

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

/-- Integrate the conjugation pullback of `f` over the unitary group. On the regular
torus it is the quotient orbital integral multiplied by the centralizer mass. -/
def torusOrbitGroupIntegral (μ : Measure G) (f : G → ℂ) (θ : Angles) : ℂ :=
  ∫ g, f (g⁻¹ * torusPoint ι n p θ * g) ∂μ

private theorem continuous_of_unitaryTestFunction {f : G → ℂ}
    (hf : IsTestFunction ι n p f) : Continuous f := by
  obtain ⟨_, F, hF, hfF⟩ := hf
  rw [show f = F ∘ unitaryMatrices ι n p from funext hfF]
  exact hF.continuous.comp isClosedEmbedding_unitaryMatrices.continuous

/-- The Weil formula for regular unitary orbit pullbacks, using the specified
compatible quotient measure. -/
theorem centralizerMass_mul_unitary_orbitalIntegral {μ : Measure G} {c : ℝ} {f : G → ℂ}
    (hf : IsTestFunction ι n p f) {θ : Angles}
    (hθ : ∀ i, Function.Injective (fun k => circlePoint (θ (i, k))))
    (M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c) :
    ((M.centralizer Set.univ).toReal : ℂ) *
        orbitalIntegral (torusPoint ι n p θ) M.quotient f =
      torusOrbitGroupIntegral μ f θ := by
  let t := torusPoint ι n p θ
  let φ : G → ℂ := fun g => f (g⁻¹ * t * g)
  let m : ℂ := (M.centralizer Set.univ).toReal
  let : IsMulRightInvariant M.centralizer := M.rightInvariant
  have hφ : Continuous φ := (continuous_of_unitaryTestFunction hf).comp
    ((continuous_inv.mul continuous_const).mul continuous_id)
  obtain ⟨K, hK, hsupp⟩ := exists_compact_unitary_orbit_support
    (S := {θ}) isCompact_singleton (fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hθ) hf.1
  have hφK : HasCompactSupport φ :=
    hK.of_isClosed_subset (isClosed_tsupport φ) (hsupp θ (by simp))
  have hleft (g : G) (h : pointCentralizer ι n p t) : φ (h.val * g) = φ g :=
    congrArg f (twistedConj_left_mul (MonoidHom.id G) t h g)
  have haverage : quotientAverage (pointCentralizer ι n p t) M.centralizer φ =
      fun q => m * twistedOrbitFunction (MonoidHom.id G) t f q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientAverage_mk, twistedOrbitFunction_mk]
      simp_rw [hleft g]
      rw [integral_const]
      change (M.centralizer Set.univ).toReal • φ g = m * φ g
      exact Algebra.smul_def _ _
  change m * (∫ q, twistedOrbitFunction (MonoidHom.id G) t f q ∂M.quotient) =
    ∫ g, φ g ∂μ
  rw [← M.compatible.integral_formula φ hφ hφK, haverage]
  exact (integral_const_mul m _).symm

private theorem contDiff_angleMatrices : ContDiff ℝ ∞ (angleMatrices ι n) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  by_cases hab : a = b
  · subst b
    have h := contDiff_apply (n := ∞) ℝ (fun _ : ι × Fin n => ℝ) (i, a)
    simpa only [angleMatrices, Matrix.diagonal_apply_eq, circlePoint, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Function.comp_def, Complex.real_smul,
      mul_one] using
      ((Real.contDiff_cos.comp h).smul_const (1 : ℂ)).add
        ((Real.contDiff_sin.comp h).smul_const Complex.I)
  · simpa [angleMatrices, Matrix.diagonal_apply_ne _ hab] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : Angles => (0 : ℂ)))

private theorem contDiff_productMatrices_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : E → A} (hU : ContDiff ℝ ∞ U) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun x => U x * V x) := by
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => ?_
  simp only [Pi.mul_apply, Matrix.mul_apply]
  exact ContDiff.sum fun k _ =>
    (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hU i) a) k).mul
      (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp hV i) k) b)

/-- For a test function, the group integral of its orbit pullback is smooth on every
open set of angles with injective spectra in each factor. -/
theorem contDiffOn_torusOrbitGroupIntegral {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
    {f : G → ℂ} (hf : IsTestFunction ι n p f)
    {U : Set Angles} (hU : IsOpen U)
    (hreg : ∀ θ ∈ U, ∀ i, Function.Injective (fun k => circlePoint (θ (i, k)))) :
    ContDiffOn ℝ ∞ (torusOrbitGroupIntegral μ f) U := by
  obtain ⟨hfK, F, hF, hfF⟩ := hf
  intro θ hθ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hθ)
  have hclosedBall : Metric.closedBall θ (r / 2) ⊆ U := fun _ hy =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (half_lt_self hr)))
  obtain ⟨K, hK, hsupp⟩ := exists_compact_unitary_orbit_support (isCompact_closedBall θ (r / 2))
    (fun y hy => hreg y (hclosedBall hy)) hfK
  let a (g : G) := (unitaryMatrices ι n p g⁻¹, unitaryMatrices ι n p g)
  have hmat : Continuous (unitaryMatrices ι n p) := isClosedEmbedding_unitaryMatrices.continuous
  have ha : Continuous a := (hmat.comp continuous_inv).prodMk hmat
  let Ψ (z : (A × A) × Angles) :=
    F (z.1.1 * angleMatrices ι n z.2 * z.1.2)
  have hΨ : ContDiff ℝ ∞ Ψ := hF.comp
    (contDiff_productMatrices_mul
      (contDiff_productMatrices_mul (contDiff_fst.comp contDiff_fst)
        (contDiff_angleMatrices.comp contDiff_snd))
      (contDiff_snd.comp contDiff_fst))
  have hI := contDiff_setIntegral_comp (μ := μ) hK ha hΨ
  apply ContDiffAt.contDiffWithinAt (hI.contDiffAt.congr_of_eventuallyEq ?_)
  filter_upwards [Metric.ball_mem_nhds θ (half_pos hr)] with y hy
  have heq (g : G) : Ψ (a g, y) = f (g⁻¹ * torusPoint ι n p y * g) :=
    (hfF (g⁻¹ * torusPoint ι n p y * g)).symm
  simp_rw [heq, torusOrbitGroupIntegral]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg =>
    not_not.mp fun hfg => hg (hsupp y (Metric.ball_subset_closedBall hy) (subset_closure hfg))).symm

end

end Langlands.RealReductive

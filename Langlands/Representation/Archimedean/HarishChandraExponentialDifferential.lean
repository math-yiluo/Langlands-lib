import Langlands.Analysis.ExponentialDifferenceFactor
import Langlands.Geometry.Manifold.AdjointOneParameterExponential
import Langlands.Geometry.Manifold.BoundarylessExponential
import Langlands.Representation.Archimedean.RightCoordinateDensity
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The right-translated differential of the Lie group exponential -/

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [T2Space G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

omit [T2Space G] in
/-- The product rule for derivatives translated to the identity on the right. -/
theorem rightCoordinateDerivative_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : F → G} {p : F} (hf : MDifferentiableAt 𝓘(ℝ, F) I f p)
    (hg : MDifferentiableAt 𝓘(ℝ, F) I g p) :
    let A : E →L[ℝ] E := groupTangentConjugation I (f p)
    rightCoordinateDerivative I (fun q => f q * g q) p =
      rightCoordinateDerivative I f p + A.comp (rightCoordinateDerivative I g p) := by
  dsimp only
  let F₁ (q : F) := f q * (f p)⁻¹
  let G₁ (q : F) := g q * (g p)⁻¹
  let C (x : G) := f p * x * (f p)⁻¹
  have hF₁ : MDifferentiableAt 𝓘(ℝ, F) I F₁ p :=
    (mdifferentiableAt_mul_right (I := I)).comp p hf
  have hG₁ : MDifferentiableAt 𝓘(ℝ, F) I G₁ p :=
    (mdifferentiableAt_mul_right (I := I)).comp p hg
  have hF₀ : F₁ p = 1 := mul_inv_cancel _
  have hG₀ : G₁ p = 1 := mul_inv_cancel _
  have hC₀ : C (G₁ p) = 1 := by simp [C, hG₀]
  have hC : HasMFDerivAt I I C (G₁ p) (groupTangentConjugation I (f p)) := by
    rw [hG₀]
    exact (mdifferentiableAt_conjugation I (f p) 1).hasMFDerivAt
  have hm := ((contMDiff_mul (G := G) I ∞).mdifferentiable (by simp)) ((1 : G), (1 : G))
  have hm' : HasMFDerivAt (I.prod I) I (fun z : G × G => z.1 * z.2)
      ((1 : G), (1 : G)) (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) := by
    refine hm.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun z => ?_)
    rw [mfderiv_prod_eq_add_apply hm]
    change (mfderiv I I (fun x : G => x * 1) 1) z.1 +
      (mfderiv I I (fun x : G => 1 * x) 1) z.2 = z.1 + z.2
    rw [show (fun x : G => x * 1) = id from funext mul_one,
      show (fun x : G => 1 * x) = id from funext one_mul, mfderiv_id]
    rfl
  have hp : (F₁ p, C (G₁ p)) = ((1 : G), (1 : G)) := by rw [hF₀, hC₀]
  have hd := (hp ▸ hm').comp p (hF₁.hasMFDerivAt.prodMk (hC.comp p hG₁.hasMFDerivAt))
  have heq : (fun q => (f q * g q) * (f p * g p)⁻¹) = fun q => F₁ q * C (G₁ q) := by
    funext q
    simp only [F₁, G₁, C]
    group
  unfold rightCoordinateDerivative
  rw [heq]
  exact hd.mfderiv

variable [I.Boundaryless] [CompleteSpace E]

/-- Scaling the initial tangent and evaluating at one is evaluation at the
    corresponding time in the original one-parameter subgroup. -/
theorem boundarylessExponential_smul_eq_time (X : E) (t : ℝ) :
    boundarylessExponential (G := G) I (t • X) =
      boundarylessOneParameterSubgroup (I := I) X (Multiplicative.ofAdd t) := by
  let c (s : ℝ) := boundarylessOneParameterSubgroup (I := I) (G := G) X (Multiplicative.ofAdd s)
  let d (s : ℝ) :=
    boundarylessOneParameterSubgroup (I := I) (G := G) (t • X) (Multiplicative.ofAdd s)
  let v := mulInvariantVectorField (I := I) (G := G) (t • X)
  have hc : IsMIntegralCurve (c ∘ (· * t)) v := by
    change IsMIntegralCurve (c ∘ (· * t)) (mulInvariantVectorField (t • X))
    rw [mulInvariantVectorField_smul]
    exact (isMIntegralCurve_boundarylessOneParameterSubgroup X).comp_mul t
  have hd : IsMIntegralCurve d v := isMIntegralCurve_boundarylessOneParameterSubgroup _
  let : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  have hv : ContMDiff I I.tangent 1 (fun z => (⟨z, v z⟩ : TangentBundle I G)) :=
    (contMDiff_mulInvariantVectorField (t • X)).of_le (by simp)
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
    hv hd hc (by simp [d, c])
  simpa only [d, c, boundarylessExponential, comp_apply, one_mul] using congrFun h 1

private theorem boundarylessExponential_add_times (X : E) (s t : ℝ) :
    boundarylessExponential (G := G) I ((s + t) • X) =
      boundarylessExponential I (s • X) * boundarylessExponential I (t • X) := by
  simp only [boundarylessExponential_smul_eq_time]
  exact (boundarylessOneParameterSubgroup (I := I) X).map_mul
    (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)

variable [FiniteDimensional ℝ E]

/-- The exponential differential transported to the identity by right
    translation is the integral of the adjoint one-parameter group. -/
theorem rightCoordinateDerivative_boundarylessExponential (X : E) :
    rightCoordinateDerivative I (boundarylessExponential (G := G) I) X =
      expDifferenceFactor (continuousLieAdjoint (G := G) I X) := by
  let f := boundarylessExponential (G := G) I
  let A (t : ℝ) : E →L[ℝ] E := groupTangentConjugation I (f (t • X))
  let Q : E → E →L[ℝ] E := rightCoordinateDerivative I f
  let M (t : ℝ) := t • Q (t • X)
  have hf : ContMDiff 𝓘(ℝ, E) I ∞ f := contMDiff_boundarylessExponential I
  have hQ : Continuous Q := (contDiff_rightCoordinateDerivative I hf).continuous
  have hQ₀ : Q 0 = 1 := by
    change (mfderiv 𝓘(ℝ, E) I (fun z => f z * (f 0)⁻¹) 0 : E →L[ℝ] E) = (1 : E →L[ℝ] E)
    have h : (fun z => f z * (f 0)⁻¹) = f := by
      funext z
      simp [f]
    rw [h]
    exact (hasMFDerivAt_boundarylessExponential_zero I (G := G)).mfderiv
  have hScale (t : ℝ) :
      rightCoordinateDerivative I (fun z : E => f (t • z)) X = M t := by
    let L : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
    have h := rightCoordinateDerivative_comp I (f := f) (p := X) (q := L)
      (hf.mdifferentiable (by simp) (L X)) L.differentiableAt
    rw [L.fderiv] at h
    exact h.trans (ContinuousLinearMap.ext fun y => by
      change Q (t • X) (t • y) = t • Q (t • X) y
      rw [map_smul])
  have hAdd (t s : ℝ) : M (t + s) = M t + (A t).comp (M s) := by
    rw [← hScale, ← hScale, ← hScale]
    have h := funext (boundarylessExponential_add_times (G := G) I · t s)
    change (fun z : E => f ((t + s) • z)) = (fun z => f (t • z) * f (s • z)) at h
    rw [h]
    exact rightCoordinateDerivative_mul I
      ((hf.comp ((t • ContinuousLinearMap.id ℝ E).contDiff.contMDiff)).mdifferentiable (by simp) X)
      ((hf.comp ((s • ContinuousLinearMap.id ℝ E).contDiff.contMDiff)).mdifferentiable (by simp) X)
  have hd (t : ℝ) : HasDerivAt M (A t) t := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    let L := ContinuousLinearMap.compL ℝ E E E (A t)
    have hLim : Tendsto (fun s : ℝ => Q (s • X)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have h := (hQ.comp (continuous_id.smul continuous_const : Continuous (fun s : ℝ => s • X))).continuousAt
        (x := 0)
      have h₀ : Q ((0 : ℝ) • X) = 1 := by rw [zero_smul, hQ₀]
      change Tendsto (fun s : ℝ => Q (s • X)) (𝓝 0) (𝓝 (Q ((0 : ℝ) • X))) at h
      rw [h₀] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hL : L 1 = A t := ContinuousLinearMap.ext fun _ => rfl
    have h := (L.continuous.tendsto 1).comp hLim
    rw [hL] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs₀ : s ≠ 0 := hs
    rw [hAdd, add_sub_cancel_left]
    change L (Q (s • X)) = s⁻¹ • L (s • Q (s • X))
    rw [map_smul, smul_smul, inv_mul_cancel₀ hs₀, one_smul]
  have hA (t : ℝ) : A t = NormedSpace.exp (t • continuousLieAdjoint (G := G) I X) := by
    change (groupTangentConjugation I (boundarylessExponential I (t • X)) : E →L[ℝ] E) = _
    rw [boundarylessExponential_smul_eq_time, groupTangentConjugation_boundarylessOneParameterSubgroup]
  have hAc : Continuous A := by
    rw [funext hA]
    have hexp : Continuous (NormedSpace.exp : (E →L[ℝ] E) → E →L[ℝ] E) :=
      continuous_iff_continuousAt.mpr fun T => (NormedSpace.exp_analytic (𝕂 := ℝ) T).continuousAt
    exact hexp.comp (continuous_id.smul continuous_const)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hAc.intervalIntegrable 0 1)
  rw [funext hA] at hftc
  change expDifferenceFactor (continuousLieAdjoint (G := G) I X) = M 1 - M 0 at hftc
  simpa only [M, one_smul, zero_smul, sub_zero, Q] using hftc.symm

/-- The signed Jacobian of exponential coordinates, normalized by right
    translation to the identity. -/
def exponentialJacobian (X : E) : ℝ :=
  (expDifferenceFactor (continuousLieAdjoint (G := G) I X)).det

theorem rightCoordinateDensity_boundarylessExponential (X : E) :
    rightCoordinateDensity I (ContinuousLinearEquiv.refl ℝ E)
      (boundarylessExponential (G := G) I) X = |exponentialJacobian (G := G) I X| := by
  unfold rightCoordinateDensity exponentialJacobian
  rw [rightCoordinateDerivative_boundarylessExponential]
  rfl

theorem contDiff_exponentialJacobian : ContDiff ℝ ∞ (exponentialJacobian (G := G) I) := by
  have heq : exponentialJacobian (G := G) I =
      ContinuousLinearMap.det ∘ rightCoordinateDerivative I (boundarylessExponential (G := G) I) :=
    funext fun X => by
      rw [comp_apply, rightCoordinateDerivative_boundarylessExponential]
      rfl
  rw [heq]
  exact contDiff_continuousLinearMap_det.comp
    (contDiff_rightCoordinateDerivative I (contMDiff_boundarylessExponential (G := G) I))

omit [T2Space G] [LieGroup I ∞ G] [I.Boundaryless] [FiniteDimensional ℝ E] in
@[simp]
theorem exponentialJacobian_zero : exponentialJacobian (G := G) I 0 = 1 := by
  simp only [exponentialJacobian, map_zero, expDifferenceFactor_zero]
  exact map_one (LinearMap.det : (E →ₗ[ℝ] E) →* ℝ)

theorem eventually_exponentialJacobian_pos :
    ∀ᶠ X in 𝓝 (0 : E), 0 < exponentialJacobian (G := G) I X :=
  (isOpen_lt continuous_const (contDiff_exponentialJacobian (G := G) I).continuous).mem_nhds (by simp)

end Langlands.Archimedean

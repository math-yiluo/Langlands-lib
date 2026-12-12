import Langlands.Analysis.HolomorphicSystemPeriods
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! # Descent through coordinatewise complex exponentiation -/

noncomputable section

open Set
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι : Type*}

/-- Evaluate a function of logarithmic coordinates at the principal logarithms. -/
def logarithmicDescent {E : Type*} (F : (ι → ℂ) → E) (z : ι → ℂ) : E :=
  F (fun i => Complex.log (z i))

theorem logarithmicDescent_coordinateExp {E : Type*} {r : ι → ℝ} {F : (ι → ℂ) → E}
    (hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w)
    {w : ι → ℂ} (hw : w ∈ logarithmicDomain r) :
    logarithmicDescent F (coordinateExp w) = F w := by
  have h : coordinateExp (fun i => Complex.log (coordinateExp w i)) = coordinateExp w :=
    funext fun i => Complex.exp_log (Complex.exp_ne_zero _)
  obtain ⟨n, hn⟩ := (coordinateExp_eq_coordinateExp_iff _ _).mp h
  change F (fun i => Complex.log (coordinateExp w i)) = F w
  rw [hn, hperiod w hw]

/-- Descend logarithmic coordinates while keeping the remaining parameters fixed. -/
def logarithmicParameterDescent {X E : Type*} (F : X × (ι → ℂ) → E)
    (q : X × (ι → ℂ)) : E :=
  logarithmicDescent (fun w => F (q.1, w)) q.2

theorem logarithmicParameterDescent_coordinateExp {X E : Type*} {U : Set X}
    {r : ι → ℝ} {F : X × (ι → ℂ) → E}
    (hperiod : ∀ p ∈ U, ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ,
      F (p, w + logarithmicPeriod n) = F (p, w))
    {p : X} (hp : p ∈ U) {w : ι → ℂ} (hw : w ∈ logarithmicDomain r) :
    logarithmicParameterDescent F (p, coordinateExp w) = F (p, w) :=
  logarithmicDescent_coordinateExp (hperiod p hp) hw

section Finite

variable [Fintype ι]

theorem isOpen_logarithmicDomain (r : ι → ℝ) : IsOpen (logarithmicDomain r) := by
  have heq : logarithmicDomain r = ⋂ i, {w : ι → ℂ | (w i).re < r i} := by
    ext w
    simp [logarithmicDomain]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (Complex.continuous_re.comp (continuous_apply i)) continuous_const

theorem isOpen_puncturedPolydisc (r : ι → ℝ) : IsOpen (puncturedPolydisc r) := by
  have heq : puncturedPolydisc r = ⋂ i, {z : ι → ℂ | z i ≠ 0 ∧ ‖z i‖ < Real.exp (r i)} := by
    ext z
    simp [puncturedPolydisc]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne_fun (continuous_apply i) continuous_const).inter
      (isOpen_lt (continuous_apply i).norm continuous_const)

private theorem exists_local_logarithm {r : ι → ℝ} {z : ι → ℂ} (hz : z ∈ puncturedPolydisc r) :
    ∃ L : (ι → ℂ) → ι → ℂ, AnalyticAt ℂ L z ∧
      MapsTo L (puncturedPolydisc r) (logarithmicDomain r) ∧
      EqOn (coordinateExp ∘ L) id (puncturedPolydisc r) := by
  let L : (ι → ℂ) → ι → ℂ := fun y i => Complex.log (y i / z i) + Complex.log (z i)
  have hLexp (y : ι → ℂ) (hy : y ∈ puncturedPolydisc r) : coordinateExp (L y) = y := by
    funext i
    change Complex.exp (Complex.log (y i / z i) + Complex.log (z i)) = y i
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hy i).1 (hz i).1),
      Complex.exp_log (hz i).1, div_mul_cancel₀ _ (hz i).1]
  refine ⟨L, analyticAt_pi_iff.mpr fun i => ?_, fun y hy i => ?_, hLexp⟩
  · have hdiv : AnalyticAt ℂ (fun y : ι → ℂ => y i / z i) z := by
      simp only [div_eq_mul_inv]
      exact ((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).smulRight (z i)⁻¹).analyticAt z
    refine (hdiv.clog ?_).add analyticAt_const
    rw [div_self (hz i).1]
    exact Complex.one_mem_slitPlane
  · apply Real.exp_lt_exp.mp
    rw [← Complex.norm_exp]
    exact (congrArg norm (congrFun (hLexp y hy) i)).trans_lt (hy i).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {r : ι → ℝ} {F : (ι → ℂ) → E}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem eventuallyEq_logarithmicDescent
    (hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w)
    {L : (ι → ℂ) → ι → ℂ} (hL : MapsTo L (puncturedPolydisc r) (logarithmicDomain r))
    (hLexp : EqOn (coordinateExp ∘ L) id (puncturedPolydisc r))
    {z : ι → ℂ} (hz : z ∈ puncturedPolydisc r) :
    logarithmicDescent F =ᶠ[𝓝 z] F ∘ L := by
  filter_upwards [(isOpen_puncturedPolydisc r).mem_nhds hz] with y hy
  exact (congrArg (logarithmicDescent F) (hLexp hy)).symm.trans
    (logarithmicDescent_coordinateExp hperiod (hL hy))

/-- A periodic complex differentiable function descends to a complex differentiable
function on the punctured polydisc. -/
theorem differentiableOn_logarithmicDescent
    (hF : DifferentiableOn ℂ F (logarithmicDomain r))
    (hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w) :
    DifferentiableOn ℂ (logarithmicDescent F) (puncturedPolydisc r) := by
  intro z hz
  obtain ⟨L, hL, hLmem, hLexp⟩ := exists_local_logarithm hz
  have h := (hF (L z) (hLmem hz)).differentiableAt
    ((isOpen_logarithmicDomain r).mem_nhds (hLmem hz))
  exact ((h.comp z hL.differentiableAt).congr_of_eventuallyEq
    (eventuallyEq_logarithmicDescent hperiod hLmem hLexp hz)).differentiableWithinAt

/-- A jointly holomorphic function periodic in its logarithmic coordinates
descends jointly in the exponential coordinates and the parameters. -/
theorem differentiableOn_logarithmicParameterDescent
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {U : Set X} {G : X × (ι → ℂ) → E} (hU : IsOpen U)
    (hG : DifferentiableOn ℂ G (U ×ˢ logarithmicDomain r))
    (hperiod : ∀ p ∈ U, ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ,
      G (p, w + logarithmicPeriod n) = G (p, w)) :
    DifferentiableOn ℂ (logarithmicParameterDescent G) (U ×ˢ puncturedPolydisc r) := by
  intro q hq
  obtain ⟨L, hL, hLmem, hLexp⟩ := exists_local_logarithm hq.2
  let lift (y : X × (ι → ℂ)) := (y.1, L y.2)
  have hlift : DifferentiableAt ℂ lift q :=
    differentiableAt_fst.prodMk (hL.differentiableAt.comp q differentiableAt_snd)
  have hmem : lift q ∈ U ×ˢ logarithmicDomain r := ⟨hq.1, hLmem hq.2⟩
  have hdiff := (hG _ hmem).differentiableAt
    ((hU.prod (isOpen_logarithmicDomain r)).mem_nhds hmem)
  have heq : logarithmicParameterDescent G =ᶠ[𝓝 q] G ∘ lift := by
    filter_upwards [(hU.prod (isOpen_puncturedPolydisc r)).mem_nhds hq] with y hy
    change logarithmicDescent (fun w => G (y.1, w)) y.2 = G (y.1, L y.2)
    exact (congrArg (logarithmicDescent (fun w => G (y.1, w))) (hLexp hy.2)).symm.trans
      (logarithmicDescent_coordinateExp (hperiod y.1 hy.1) (hLmem hy.2))
  exact ((hdiff.comp q hlift).congr_of_eventuallyEq heq).differentiableWithinAt

/-- A periodic analytic function descends to an analytic function on the punctured polydisc. -/
theorem analyticOnNhd_logarithmicDescent
    (hF : AnalyticOnNhd ℂ F (logarithmicDomain r))
    (hperiod : ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ, F (w + logarithmicPeriod n) = F w) :
    AnalyticOnNhd ℂ (logarithmicDescent F) (puncturedPolydisc r) := by
  intro z hz
  obtain ⟨L, hL, hLmem, hLexp⟩ := exists_local_logarithm hz
  exact ((hF (L z) (hLmem hz)).comp hL).congr
    (eventuallyEq_logarithmicDescent hperiod hLmem hLexp hz).symm

end Finite

end Langlands.Analysis

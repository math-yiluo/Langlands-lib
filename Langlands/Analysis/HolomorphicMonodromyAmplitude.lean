import Langlands.Analysis.HolomorphicMonodromyTuple
import Langlands.Analysis.HolomorphicSystemDescent
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Cancellation of logarithmic periods on a monodromy block -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι : Type*} [Fintype ι]

/-- Normalize logarithmic coordinates so a positive period adds one. -/
def logarithmicPeriodParameter (w : ι → ℂ) : ι → ℂ :=
  fun i => w i / (2 * Real.pi * Complex.I)

omit [Fintype ι] in
theorem logarithmicPeriodParameter_add_period (w : ι → ℂ) (n : ι → ℤ) :
    logarithmicPeriodParameter (w + logarithmicPeriod n) =
      logarithmicPeriodParameter w + fun i => (n i : ℂ) := by
  have hτ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  funext i
  simp only [logarithmicPeriodParameter, Pi.add_apply, logarithmicPeriod, add_div,
    mul_div_cancel_right₀ _ hτ]

theorem differentiable_logarithmicPeriodParameter :
    Differentiable ℂ (logarithmicPeriodParameter : (ι → ℂ) → (ι → ℂ)) := by
  rw [differentiable_pi]
  intro i
  simp only [logarithmicPeriodParameter, div_eq_mul_inv]
  exact (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).differentiable.mul (differentiable_const _)

/-- Invariance under the basic periods implies invariance under the full lattice. -/
theorem logarithmic_periodic_of_single {E : Type*} [DecidableEq ι] {r : ι → ℝ}
    {F : (ι → ℂ) → E}
    (h : ∀ w ∈ logarithmicDomain r, ∀ i : ι, F (w + logarithmicPeriod (Pi.single i 1)) = F w)
    {w : ι → ℂ} (hw : w ∈ logarithmicDomain r) (n : ι → ℤ) :
    F (w + logarithmicPeriod n) = F w := by
  let periods : AddSubgroup (ι → ℤ) :=
    { carrier := {n | ∀ w ∈ logarithmicDomain r, F (w + logarithmicPeriod n) = F w}
      zero_mem' := fun w _ => by simp
      add_mem' := by
        intro a b ha hb w hw
        rw [logarithmicPeriod_add, ← add_assoc,
          hb _ (mapsTo_logarithmicPeriod r a hw), ha w hw]
      neg_mem' := by
        intro a ha w hw
        have heq := ha _ (mapsTo_logarithmicPeriod r (-a) hw)
        rw [add_assoc, ← logarithmicPeriod_add, neg_add_cancel, logarithmicPeriod_zero,
          add_zero] at heq
        exact heq.symm }
  have hbasic (i : ι) : Pi.single i (1 : ℤ) ∈ periods := fun w hw => h w hw i
  have hall (i : ι) : Pi.single i (n i) ∈ periods := by
    convert periods.zsmul_mem (hbasic i) (n i) using 1
    ext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  have hn : (∑ i, Pi.single i (n i)) = n := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact Pi.single_eq_of_ne hj.symm _
    · exact fun hi => (hi (Finset.mem_univ _)).elim
  have hn' : n ∈ periods := hn ▸ periods.sum_mem (fun i _ => hall i)
  exact hn' w hw

section Amplitude

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Precompose evaluation with the opposite complex powers of the period operators. -/
def logarithmicMonodromyAmplitude (ev : (ι → ℂ) → V →L[ℂ] E)
    (χ : ι → ℂ) (N : ι → V →L[ℂ] V) (d : ι → ℕ)
    (hcomm : ∀ i j, Commute (N i) (N j)) (w : ι → ℂ) : V →L[ℂ] E :=
  (ev w).comp (monodromyTuplePower χ N d hcomm (-logarithmicPeriodParameter w))

variable {ev : (ι → ℂ) → V →L[ℂ] E} {χ : ι → ℂ} {N : ι → V →L[ℂ] V} {d : ι → ℕ}
  (hcomm : ∀ i j, Commute (N i) (N j)) {r : ι → ℝ}

theorem differentiableOn_logarithmicMonodromyAmplitude
    (hev : DifferentiableOn ℂ ev (logarithmicDomain r)) :
    DifferentiableOn ℂ (logarithmicMonodromyAmplitude ev χ N d hcomm) (logarithmicDomain r) :=
  hev.clm_comp (((differentiable_monodromyTuplePower χ N d hcomm).comp
    differentiable_logarithmicPeriodParameter.neg).differentiableOn)

theorem logarithmicMonodromyAmplitude_periodic [DecidableEq ι] (hN : ∀ i, N i ^ d i = 0)
    (hev : ∀ w ∈ logarithmicDomain r, ∀ i : ι,
      ev (w + logarithmicPeriod (Pi.single i 1)) =
        (ev w).comp (monodromyBlockPower (χ i) (N i) (d i) 1))
    {w : ι → ℂ} (hw : w ∈ logarithmicDomain r) (n : ι → ℤ) :
    logarithmicMonodromyAmplitude ev χ N d hcomm (w + logarithmicPeriod n) =
      logarithmicMonodromyAmplitude ev χ N d hcomm w := by
  refine logarithmic_periodic_of_single (fun w hw i => ?_) hw n
  have hcast : (fun j => (((Pi.single i 1 : ι → ℤ) j) : ℂ)) =
      (Pi.single i 1 : ι → ℂ) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj]
  rw [logarithmicMonodromyAmplitude, logarithmicPeriodParameter_add_period, hcast, hev w hw i,
    ← monodromyTuplePower_single hcomm hN, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.mul_def, ← monodromyTuplePower_add hcomm hN]
  congr 2
  abel

/-- Precomposition by the positive powers recovers the original evaluation. -/
theorem logarithmicMonodromyAmplitude_comp (hN : ∀ i, N i ^ d i = 0) (w : ι → ℂ) :
    (logarithmicMonodromyAmplitude ev χ N d hcomm w).comp
      (monodromyTuplePower χ N d hcomm (logarithmicPeriodParameter w)) = ev w := by
  rw [logarithmicMonodromyAmplitude, ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.mul_def,
    monodromyTuplePower_neg_mul hcomm hN]
  rfl

/-- Evaluation with fixed period operators gives a descended monodromy amplitude
that is jointly holomorphic with respect to the remaining parameters. -/
theorem exists_logarithmicParameterMonodromyAmplitude [DecidableEq ι]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {U : Set X}
    {ev : X × (ι → ℂ) → V →L[ℂ] E} (hU : IsOpen U) (hN : ∀ i, N i ^ d i = 0)
    (hev : DifferentiableOn ℂ ev (U ×ˢ logarithmicDomain r))
    (hshift : ∀ p ∈ U, ∀ w ∈ logarithmicDomain r, ∀ i : ι,
      ev (p, w + logarithmicPeriod (Pi.single i 1)) =
        (ev (p, w)).comp (monodromyBlockPower (χ i) (N i) (d i) 1)) :
    ∃ Q : X × (ι → ℂ) → V →L[ℂ] E, DifferentiableOn ℂ Q (U ×ˢ puncturedPolydisc r) ∧
      ∀ p ∈ U, ∀ w ∈ logarithmicDomain r,
        Q (p, coordinateExp w) =
          logarithmicMonodromyAmplitude (fun t => ev (p, t)) χ N d hcomm w := by
  let F (q : X × (ι → ℂ)) :=
    logarithmicMonodromyAmplitude (fun t => ev (q.1, t)) χ N d hcomm q.2
  have hF : DifferentiableOn ℂ F (U ×ˢ logarithmicDomain r) :=
    hev.clm_comp (((differentiable_monodromyTuplePower χ N d hcomm).comp
      (differentiable_logarithmicPeriodParameter.neg.comp differentiable_snd)).differentiableOn)
  have hperiod : ∀ p ∈ U, ∀ w ∈ logarithmicDomain r, ∀ n : ι → ℤ,
      F (p, w + logarithmicPeriod n) = F (p, w) :=
    fun p hp w hw n => logarithmicMonodromyAmplitude_periodic hcomm hN (hshift p hp) hw n
  exact ⟨logarithmicParameterDescent F, differentiableOn_logarithmicParameterDescent hU hF hperiod,
    fun _ hp _ hw => logarithmicParameterDescent_coordinateExp hperiod hp hw⟩

end Amplitude

end Langlands.Analysis

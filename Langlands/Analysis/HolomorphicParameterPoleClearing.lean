import Langlands.Analysis.HolomorphicPolydiscParameterExtension
import Langlands.Analysis.HolomorphicSystemPoleClearing

/-! # Clearing poles in logarithmic families with a fixed growth rate -/

noncomputable section

set_option autoImplicit false

open Set

namespace Langlands.Analysis

universe u

variable {ι : Type*} [Fintype ι]

/-- The logarithmic strip bound has one exponential rate for all parameters
in `B`. Its multiplicative constant can depend on the parameter. -/
def HasLogarithmicParameterGrowthRate {X E : Type*} [Norm E]
    (B : Set X) (r : ι → ℝ) (F : X × (ι → ℂ) → E) : Prop :=
  ∃ K : ℝ, ∀ p ∈ B, ∃ C : ℝ, 0 ≤ C ∧
    ∀ w ∈ logarithmicDomain r, (∀ i, |(w i).im| ≤ Real.pi) →
      ‖F (p, w)‖ ≤ C * Real.exp (K * ∑ i, |(w i).re|)

variable {X E : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A fixed growth rate on an open subset of parameters gives a single
monomial clearing the poles throughout the connected parameter domain,
on every smaller active polydisc. -/
theorem exists_holomorphic_parameter_monomialExtension [DecidableEq ι]
    {U B : Set X} (hU : IsOpen U) (hc : IsPreconnected U)
    (hB : IsOpen B) (hBU : B ⊆ U) (hne : B.Nonempty)
    {r s : ι → ℝ} (hr : ∀ i, r i ≤ 0) (hs : ∀ i, s i < r i)
    {f : X × (ι → ℂ) → E} (hf : DifferentiableOn ℂ f (U ×ˢ puncturedPolydisc r))
    (hgrowth : HasLogarithmicParameterGrowthRate B r (fun q => f (q.1, coordinateExp q.2))) :
    ∃ (m : ℕ) (Q : X × (ι → ℂ) → E), DifferentiableOn ℂ Q (U ×ˢ logarithmicPolydisc s) ∧
      EqOn Q (fun q => coordinateMonomial m q.2 • f q) (U ×ˢ puncturedPolydisc s) := by
  obtain ⟨K, hK⟩ := hgrowth
  obtain ⟨m, hm⟩ := exists_nat_ge K
  let F (q : X × (ι → ℂ)) := coordinateMonomial (m + 2) q.2 • f q
  let G (q : X × (ι → ℂ)) :=
    extendVanishingPolydisc (fun z => coordinateMonomial m z • f (q.1, z)) q.2
  have hpunctured :
      polydiscWithFilledCoordinates ∅ (fun i => Real.exp (s i)) (fun i => Real.exp (r i)) =
        puncturedPolydisc r := by
    ext z
    simp only [polydiscWithFilledCoordinates, puncturedPolydisc, mem_ofPred_eq,
      Finset.notMem_empty, not_false_eq_true, ite_false, true_implies, and_comm]
  have hmono : Differentiable ℂ (fun q : X × (ι → ℂ) => coordinateMonomial (m + 2) q.2) :=
    (differentiable_coordinateMonomial (ι := ι) (m + 2)).comp differentiable_snd
  have hF : DifferentiableOn ℂ F (U ×ˢ puncturedPolydisc r) :=
    hmono.differentiableOn.smul hf
  have hG (p : X) (hp : p ∈ B) :
      DifferentiableOn ℂ (fun z => G (p, z)) (logarithmicPolydisc r) := by
    obtain ⟨C, hC, hbound⟩ := hK p hp
    have hd : DifferentiableOn ℂ (fun z => f (p, z)) (puncturedPolydisc r) :=
      hf.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
        (fun _ hz => ⟨hBU hp, hz⟩)
    refine differentiableOn_extendVanishingPolydisc
      ((differentiable_coordinateMonomial m).differentiableOn.smul hd) hC (fun z hz => ?_)
    have hlog : logarithmicDescent (fun w => f (p, coordinateExp w)) z = f (p, z) :=
      congrArg (fun t => f (p, t)) (funext fun i => Complex.exp_log (hz i).1)
    have hb := norm_monomial_smul_logarithmicDescent_le hr hC hm hbound z hz
    rwa [hlog] at hb
  have heq : EqOn F G (B ×ˢ puncturedPolydisc r) := by
    intro q hq
    simp only [F, G, extendVanishingPolydisc_of_mem hq.2, ← mul_smul, coordinateMonomial,
      pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
  obtain ⟨Q, hQ, hQeq⟩ := exists_holomorphic_polydiscParameterExtension_of_slices
    hU hc hB hBU hne (fun i => Real.exp_pos (s i)) (fun i => Real.exp_lt_exp.mpr (hs i))
    (hpunctured.symm ▸ hF) hG (hpunctured.symm ▸ heq)
  exact ⟨m + 2, Q, hQ, fun q hq => hQeq ⟨hq.1, fun i => ⟨(hq.2 i).2, (hq.2 i).1⟩⟩⟩

end Langlands.Analysis

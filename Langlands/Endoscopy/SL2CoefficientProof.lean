import Langlands.Endoscopy.SL2Coefficient
import Langlands.Endoscopy.SL2TestProof
import Langlands.Endoscopy.SL2ContinuationProof
import Langlands.Endoscopy.SL2FamilyProof
import Langlands.Endoscopy.SL2JacquetProof
import Langlands.Endoscopy.TateStripProof
import Langlands.Endoscopy.GenericIntertwining.LocalCoefficient

/-! # The local coefficient on the full SL₂ principal series -/

open MeasureTheory Filter Langlands.HarmonicAnalysis Langlands.LocalFactor.PadicAbelian
open Langlands.Endoscopy.TateRecovery Langlands.Endoscopy.GenericIntertwining
open Langlands.GroupScheme.SplitExistence
open scoped Topology

namespace Langlands.Endoscopy.SL2

universe u

section Integrals

variable {K : Type u} [Field K] [TopologicalSpace K] [MeasurableSpace K]
  (ψ : UnitaryAdditiveCharacter K) (μ : AdditiveHaarMeasure K)

private theorem jacquet_integrable_of_chart [BorelSpace K] [IsTopologicalAddGroup K]
    {f : G K → ℂ}
    (h : ∀ g, Integrable (fun x => f (chart x * g)) μ.measure) :
    Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure := by
  have hi : Integrable (fun b => f (chart b)) μ.measure := by
    simpa only [mul_one] using h 1
  exact hi.mul_bdd (c := 1) (ψ.continuous_complex.comp continuous_neg).aestronglyMeasurable
    (Eventually.of_forall fun b => (ψ.norm_complex (-b)).le)

private theorem difference_intertwine {f : G K → ℂ}
    (h : ∀ g, Integrable (fun x => f (chart x * g)) μ.measure) (t : K) :
    difference t (intertwine μ f) = intertwine μ (difference t f) := by
  funext g
  simp only [difference, intertwine, mul_assoc]
  exact (integral_sub (h g) (h (g * sl2Upper t))).symm

private theorem stableOmega_scale (c : ℂ) (f : G K → ℂ) :
    stableOmega ψ μ (c • f) = c * stableOmega ψ μ f := by
  simp only [stableOmega, omega, difference, Pi.smul_apply, smul_eq_mul, ← mul_sub,
    mul_assoc, integral_const_mul, mul_div_assoc]

end Integrals

private theorem near_half : ∀ᶠ s : ℂ in 𝓝 (1 / 2 : ℂ), 0 < s.re ∧ s.re < 1 := by
  exact (Complex.continuous_re.continuousAt : ContinuousAt Complex.re (1 / 2 : ℂ)).eventually
    (Ioo_mem_nhds (by norm_num) (by norm_num))

private theorem clear_factors {ε L D A B : ℂ} (hL : L ≠ 0) (hD : D ≠ 0)
    (h : ε * D / L * (L * B) = A) : ε * B = D⁻¹ * A := by
  rw [← h, ← mul_assoc (_ / L), div_mul_cancel₀ _ hL, mul_comm ε D,
    mul_assoc D, inv_mul_cancel_left₀ hD]

private theorem analytic_reciprocal {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (T : F.TopologicalData) (χ : @Quasicharacter F.Carrier _ T.topology) :
    AnalyticOnNhd ℂ (fun s => (lFactor T χ s)⁻¹) Set.univ := by
  intro s _
  by_cases h : T.multiplicativeConductor χ = 0
  · simp only [lFactor, lFactorAt, h, ite_true, inv_inv]
    exact analyticAt_euler_denominator T _ _ s
  · simp only [lFactor, lFactorAt, h, ite_false, inv_one]
    exact analyticAt_const

/-- Continue the coefficient equation from a germ inside the open strip. -/
private theorem germ_of_strip {C A B : ℂ → ℂ}
    (hC : MeromorphicOn C Set.univ) (hA : AnalyticOnNhd ℂ A Set.univ)
    (hB : MeromorphicOn B Set.univ)
    (h : ∀ s : ℂ, 0 < s.re → s.re < 1 → C s * B s = A s) (z : ℂ) :
    LocalCoefficientGerm C A B z := by
  have hh : LocalCoefficientGerm C A B (1 / 2) := by
    filter_upwards [near_half.filter_mono nhdsWithin_le_nhds] with s hs
    exact h s hs.1 hs.2
  exact hh.continueOn isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
    hC hA.meromorphicOn hB

/-- The Tate gamma factor is the unique meromorphic local coefficient for
the full SL₂ principal series (AGIKMS, Proposition 2.7.3). -/
theorem coefficient {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (T : F.TopologicalData) : CoefficientStatement F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  intro χ ψ μ hχ hμ
  let γ := tateGamma T χ ψ μ
  have hJ := continuation F T χ μ hχ
  have hΩ := jacquet F.Carrier χ ψ μ hμ
  let v := fun s => test χ s (unitTest ψ μ hμ).val
  have hv : IsFamily χ v := (family F.Carrier χ).2.1 _
  have tests (s : ℂ) (hs : 0 < s.re) (ht : s.re < 1) :=
    testSection F T χ ψ μ s hχ hμ hs ht
  -- Only the difference at the shift defining stableOmega needs the test formula.
  have comparison (s : ℂ) (hs : 0 < s.re) (ht : s.re < 1) (f) (hf : IsSection χ s f) :
      Integrable (fun b => f (chart b) * ψ.complex (-b)) μ.measure ∧
      stableOmega ψ μ f = omega ψ μ f ∧
      γ s * stableOmega ψ μ (intertwine μ f) = omega ψ μ f := by
    have hi := ((hJ.1 s f hf).2 hs).2.1
    have hiΩ := jacquet_integrable_of_chart ψ μ hi
    have hstable := (hΩ.1 s f hf).2.2.1 hiΩ
    refine ⟨hiΩ, hstable, ?_⟩
    obtain ⟨φ, he, hφ⟩ := (hΩ.1 s f hf).1 (exists_shift ψ).choose
    rw [← hstable, stableOmega, stableOmega, difference_intertwine μ hi, he, ← mul_div_assoc]
    exact congrArg (· / (1 - ψ.complex (exists_shift ψ).choose))
      ((tests s hs ht).2.1 φ hφ).2.2.2.2.1
  have on_strip (s : ℂ) (hs : 0 < s.re) (ht : s.re < 1) (f) (hf : IsSection χ s f) :
      γ s * stableOmega ψ μ (continuedJ T χ μ s f) = stableOmega ψ μ f := by
    rw [((hJ.1 s f hf).2 hs).2.2]
    have he := comparison s hs ht f hf
    exact he.2.2.trans he.2.1.symm
  have hε : AnalyticOnNhd ℂ (epsilon T χ ψ μ.measure) Set.univ := fun s _ =>
    (epsilonAt_differentiable T (uniformizerUnit T) χ ψ.toAddChar μ.measure
      (T.multiplicativeConductor χ) (T.additiveConductor ψ)).analyticAt s
  have hD : AnalyticOnNhd ℂ (fun s => (lFactor T χ⁻¹ (1 - s))⁻¹) Set.univ := by
    intro s _
    exact (analytic_reciprocal T χ⁻¹ (1 - s) (Set.mem_univ _)).comp
      (f := fun z => 1 - z) (by fun_prop)
  have hL : MeromorphicOn (lFactor T χ) Set.univ :=
    (lFactorAt_meromorphicNFOn T (uniformizerUnit T) χ (T.multiplicativeConductor χ)).meromorphicOn
  have hγ : MeromorphicOn γ Set.univ := by
    have hdual : MeromorphicOn (fun s => lFactor T χ⁻¹ (1 - s)) Set.univ := by
      simpa only [Pi.inv_def, inv_inv] using hD.meromorphicOn.inv
    exact (hε.meromorphicOn.mul hdual).div hL
  -- The output family has parameter -s and inducing character χ⁻¹.
  have reg (f) (hf : IsFamily χ f) :
      AnalyticOnNhd ℂ (fun s => stableOmega ψ μ (regularizedJ T χ μ s (f s))) Set.univ := by
    have ha := (jacquet F.Carrier χ⁻¹ ψ μ hμ).2.2 _ (hJ.2.2.2 f hf).1
    intro s _
    simpa only [Function.comp_def, neg_neg] using (ha (-s) (Set.mem_univ _)).comp
      (f := fun z => -z) (x := s) (by fun_prop)
  have target (f) (hf : IsFamily χ f) :
      MeromorphicOn (fun s => stableOmega ψ μ (continuedJ T χ μ s (f s))) Set.univ := by
    simp only [continuedJ, stableOmega_scale]
    exact hL.mul (reg f hf).meromorphicOn
  have localCoeff : IsLocalCoefficient T χ ψ μ γ := by
    refine ⟨hγ, fun f hf z => ?_⟩
    exact germ_of_strip hγ (hΩ.2.2 f hf) (target f hf)
      (fun s hs ht => on_strip s hs ht _ (hf.1 s)) z
  refine ⟨?_, ?_, target, localCoeff, ?_⟩
  · intro s hs ht
    have htst := tests s hs ht
    refine ⟨htst.1, comparison s hs ht, fun c => ⟨fun hc => ?_, ?_⟩⟩
    · have he := (comparison s hs ht (v s) (hv.1 s)).2.2
      have hne : omega ψ μ (v s) ≠ 0 := htst.2.2.1.symm ▸ one_ne_zero
      exact mul_right_cancel₀ (right_ne_zero_of_mul (he.symm ▸ hne))
        ((hc _ (hv.1 s)).trans he.symm)
    · rintro rfl f hf
      exact (comparison s hs ht f hf).2.2
  · -- The identity after clearing Euler factors makes sense at every parameter.
    intro s w hw
    obtain ⟨f, hf, rfl⟩ := (family F.Carrier χ).2.2.1 s w hw
    refine congrFun ((hε.mul (reg f hf)).eq_of_eventuallyEq (hD.mul (hΩ.2.2 f hf))
      (z₀ := 1 / 2) ?_) s
    filter_upwards [near_half] with z hz
    obtain ⟨hr, _⟩ := tateStrip F T χ ψ μ z hχ hμ hz.1 hz.2
    have he := on_strip z hz.1 hz.2 _ (hf.1 z)
    rw [continuedJ, stableOmega_scale] at he
    exact clear_factors (lFactorAt_ne_zero_of_regular T _ _ _ _ hr.1)
      (lFactorAt_ne_zero_of_regular T _ _ _ _ hr.2) he
  · intro C hC z
    have one : (fun s => stableOmega ψ μ (v s)) = fun _ => (1 : ℂ) := by
      apply (hΩ.2.2 v hv).eq_of_eventuallyEq (fun _ _ => analyticAt_const) (z₀ := 1 / 2)
      filter_upwards [near_half] with s hs
      exact (comparison s hs.1 hs.2 _ (hv.1 s)).2.1.trans
        (tests s hs.1 hs.2).2.2.1
    apply LocalCoefficientGerm.unique (A := fun s => stableOmega ψ μ (v s))
      (B := fun s => stableOmega ψ μ (continuedJ T χ μ s (v s)))
      (hC.2 v hv z) (localCoeff.2 v hv z)
    exact Eventually.of_forall fun s => (congrFun one s).trans_ne one_ne_zero

end Langlands.Endoscopy.SL2

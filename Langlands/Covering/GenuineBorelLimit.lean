import Langlands.Covering.GenuineBorelAverageComparison
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Locally uniform limits of Borel constant terms -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Filter MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open scoped Topology

universe u v w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] [ContinuousMul E] [CompactSpace (AdeleQuotient K)]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

local notation "P" => fullUpperPattern (r := r)
local notation "hP" => fullUpperTransitive (r := r)
local notation "N" => unitriangularPattern (R := Adeles K) P hP
local notation "D" => patternAdeleDomain K P hP

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : MeasurableSpace N := borel _
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : SecondCountableTopology N :=
  (unitriangularPatternHomeomorph (R := Adeles K) P hP).secondCountableTopology

/-- Borel averaging preserves locally uniform convergence at each evaluation point. -/
abbrev BorelConstantTermPreservesLocallyUniformLimits
    (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E)
    (μ : Measure (Adeles K)) : Prop :=
  IsCovolumeOneAdeleHaar μ → Continuous l → IsCompatibleBorelLift U l →
  (∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val) →
  ∀ {ι : Type w} {L : Filter ι} {F : ι → E → ℂ} {f : E → ℂ},
    (∀ᶠ i in L, Continuous (F i) ∧
      ∀ (a : upperUnipotent r K) (g : E), F i (l (rationalUpperUnipotent a) * g) = F i g) →
    Continuous f →
    (∀ (a : upperUnipotent r K) (g : E), f (l (rationalUpperUnipotent a) * g) = f g) →
    TendstoLocallyUniformly F f L →
    ∀ g : E, Tendsto (fun i => borelConstantTerm U (F i) g) L (𝓝 (borelConstantTerm U f g))

/-- The upper unitriangular integration domain gives a compact set of evaluations at each point. -/
theorem tendsto_borelConstantTerm_of_tendstoLocallyUniformly
    (U : UnipotentLiftFamily p s) (l : upperUnipotent r (Adeles K) →* E) (μ : Measure (Adeles K)) :
    BorelConstantTermPreservesLocallyUniformLimits.{u, v, w} U l μ := by
  intro hμ hc hl hlrat ι L F f hF hf hfrat hlim g
  let ν := (patternAdeleMeasure K P hP μ).restrict D
  have : IsProbabilityMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, patternAdeleMeasure_domain K P hP μ hμ]⟩
  obtain ⟨C, hC, hDC⟩ := patternAdeleDomain_subset_compact K P hP
  let orbit (x : N) := l x.val * g
  have horbit : Continuous orbit := (hc.comp continuous_subtype_val).mul continuous_const
  have hmem : ∀ᵐ x ∂ν, x ∈ D := ae_restrict_mem (measurableSet_patternAdeleDomain K P hP)
  have hI {φ : E → ℂ} (hφ : Continuous φ) : Integrable (fun x => φ (orbit x)) ν := by
    have hcont := hφ.comp horbit
    obtain ⟨M, hM⟩ := hC.bddAbove_image hcont.norm.continuousOn
    refine Measure.integrableOn_of_bounded ?_ hcont.aestronglyMeasurable (M := M) ?_
    · rw [patternAdeleMeasure_domain K P hP μ hμ]
      exact ENNReal.one_ne_top
    · filter_upwards [hmem] with x hx
      exact hM ⟨x, hDC hx, rfl⟩
  have hUniform : TendstoUniformlyOn F f L (orbit '' C) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hC.image horbit)).mp
      hlim.tendstoLocallyUniformlyOn
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp hUniform (ε / 2) (half_pos hε)]
    with i hi hiUniform
  rw [borelConstantTerm_eq_patternIntegral U l (F i) μ hμ hc hi.1 hl hlrat hi.2,
    borelConstantTerm_eq_patternIntegral U l f μ hμ hc hf hl hlrat hfrat]
  change dist (∫ x, F i (orbit x) ∂ν) (∫ x, f (orbit x) ∂ν) < ε
  rw [dist_eq_norm, ← integral_sub (hI hi.1) (hI hf)]
  have hbound : ∀ᵐ x ∂ν, ‖F i (orbit x) - f (orbit x)‖ ≤ ε / 2 := by
    filter_upwards [hmem] with x hx
    have hdist := hiUniform (orbit x) ⟨x, hDC hx, rfl⟩
    rw [dist_comm, dist_eq_norm] at hdist
    exact hdist.le
  have hn := norm_integral_le_of_norm_le_const hbound
  rw [probReal_univ, mul_one] at hn
  exact hn.trans_lt (half_lt_self hε)

end Langlands.Covering.GenuineAutomorphic

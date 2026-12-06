import Langlands.Covering.GenuineBorelLimit
import Langlands.Analysis.Meromorphic.AnalyticSystems
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Borel constant terms of holomorphic families of continuous functions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Filter MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Analysis.Meromorphic
open scoped Topology Manifold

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

omit [CompactSpace (AdeleQuotient K)] in
private theorem integrable_orbit (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : IsCovolumeOneAdeleHaar μ) {l : upperUnipotent r (Adeles K) →* E} (hc : Continuous l)
    (g : E) {φ : E → ℂ} (hφ : Continuous φ) :
    Integrable (fun x : N => φ (l x.val * g)) ((patternAdeleMeasure K P hP μ).restrict D) := by
  obtain ⟨C, hC, hDC⟩ := patternAdeleDomain_subset_compact K P hP
  have hcont : Continuous (fun x : N => φ (l x.val * g)) :=
    hφ.comp ((hc.comp continuous_subtype_val).mul continuous_const)
  obtain ⟨M, hM⟩ := hC.bddAbove_image hcont.norm.continuousOn
  refine Measure.integrableOn_of_bounded ?_ hcont.aestronglyMeasurable (M := M) ?_
  · rw [patternAdeleMeasure_domain K P hP μ hμ]
    exact ENNReal.one_ne_top
  · filter_upwards [ae_restrict_mem (measurableSet_patternAdeleDomain K P hP)] with x hx
    exact hM ⟨x, hDC hx, rfl⟩

/-- The integral of `φ (l n · g)` over the fundamental domain of the full upper unitriangular
pattern, for the restricted pattern measure built from `μ`, as a continuous linear form on
`C(E, ℂ)` with the compact-open topology. For continuous `φ` left invariant under the rational
upper unitriangular matrices it is the Borel constant term at `g`
(`borelConstantTerm_eq_borelDomainAverage`). -/
def borelDomainAverage (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : IsCovolumeOneAdeleHaar μ) (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l)
    (g : E) : C(E, ℂ) →L[ℂ] ℂ where
  toFun φ := ∫ x, φ (l x.val * g) ∂((patternAdeleMeasure K P hP μ).restrict D)
  map_add' φ ψ := by
    simp only [ContinuousMap.add_apply]
    exact integral_add (integrable_orbit μ hμ hc g φ.continuous)
      (integrable_orbit μ hμ hc g ψ.continuous)
  map_smul' c φ := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply]
    exact integral_smul c _
  cont := by
    obtain ⟨C, hC, hDC⟩ := patternAdeleDomain_subset_compact K P hP
    let ν := (patternAdeleMeasure K P hP μ).restrict D
    have : IsProbabilityMeasure ν := ⟨by
      rw [Measure.restrict_apply_univ, patternAdeleMeasure_domain K P hP μ hμ]⟩
    let orbit (x : N) : E := l x.val * g
    have horbit : Continuous orbit := (hc.comp continuous_subtype_val).mul continuous_const
    have hmem : ∀ᵐ x ∂ν, x ∈ D := ae_restrict_mem (measurableSet_patternAdeleDomain K P hP)
    refine continuous_iff_continuousAt.2 fun φ => ?_
    have hU : TendstoUniformlyOn (fun (ψ : C(E, ℂ)) (y : E) => ψ y) φ (𝓝 φ) (orbit '' C) :=
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp tendsto_id _
        (hC.image horbit)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU (ε / 2) (half_pos hε)] with ψ hψ
    change dist (∫ x, ψ (orbit x) ∂ν) (∫ x, φ (orbit x) ∂ν) < ε
    rw [dist_eq_norm, ← integral_sub (integrable_orbit μ hμ hc g ψ.continuous)
      (integrable_orbit μ hμ hc g φ.continuous)]
    have hbound : ∀ᵐ x ∂ν, ‖ψ (orbit x) - φ (orbit x)‖ ≤ ε / 2 := by
      filter_upwards [hmem] with x hx
      have hdist := hψ (orbit x) ⟨x, hDC hx, rfl⟩
      rw [dist_comm, dist_eq_norm] at hdist
      exact hdist.le
    have hn := norm_integral_le_of_norm_le_const hbound
    rw [probReal_univ, mul_one] at hn
    exact hn.trans_lt (half_lt_self hε)

/-- For a compatible continuous lift agreeing with the rational splitting, the Borel constant
term at `g` of a continuous function left invariant under the rational upper unitriangular
matrices is its average `borelDomainAverage`. -/
theorem borelConstantTerm_eq_borelDomainAverage (U : UnipotentLiftFamily p s)
    (μ : @Measure (Adeles K) (borel (Adeles K))) (hμ : IsCovolumeOneAdeleHaar μ)
    (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (hl : IsCompatibleBorelLift U l)
    (hlrat : ∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val) (φ : C(E, ℂ))
    (hφ : ∀ (a : upperUnipotent r K) (x : E), φ (l (rationalUpperUnipotent a) * x) = φ x)
    (g : E) :
    borelConstantTerm U φ g = borelDomainAverage μ hμ l hc g φ :=
  borelConstantTerm_eq_patternIntegral U l φ μ hμ hc φ.continuous hl hlrat hφ g

/-- For a compatible continuous lift agreeing with the rational splitting and a covolume-one
Haar measure, the Borel constant term at each `g` of a weakly holomorphic family of continuous
functions (values in `C(E, ℂ)` with the compact-open topology), each left invariant under the
rational upper unitriangular matrices, is holomorphic on the same set. -/
abbrev BorelConstantTermPreservesHolomorphy (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    Prop :=
  IsCovolumeOneAdeleHaar μ → Continuous l → IsCompatibleBorelLift U l →
  (∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val) →
  ∀ {X : Type w} [NormedAddCommGroup X] [NormedSpace ℂ X] (H : X → C(E, ℂ)) (W : Set X),
    IsHolomorphicOn 𝓘(ℂ, X) H W →
    (∀ ν ∈ W, ∀ (a : upperUnipotent r K) (x : E),
      H ν (l (rationalUpperUnipotent a) * x) = H ν x) →
    ∀ g : E, DifferentiableOn ℂ (fun ν => borelConstantTerm U (H ν) g) W

theorem borelConstantTerm_preservesHolomorphy (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    BorelConstantTermPreservesHolomorphy.{u, v, w} U l μ := by
  intro hμ hc hl hlrat X _ _ H W hH hHrat g
  have h := mdifferentiableOn_iff_differentiableOn.mp (hH (borelDomainAverage μ hμ l hc g))
  refine h.congr fun ν hν => ?_
  exact borelConstantTerm_eq_borelDomainAverage U μ hμ l hc hl hlrat (H ν) (hHrat ν hν) g

/-- Under the hypotheses of `BorelConstantTermPreservesHolomorphy`, let `W` be a neighbourhood
of `ν₀` and let functions `F ν` agree with `H ν` eventually along a filter `L` finer than the
neighbourhood filter of `ν₀`. Then the Borel constant term of `F ν` at every `g` tends along `L`
to the Borel constant term of `H ν₀` at `g`. -/
abbrev BorelConstantTermHolomorphicLimit (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    Prop :=
  IsCovolumeOneAdeleHaar μ → Continuous l → IsCompatibleBorelLift U l →
  (∀ a : upperUnipotent r K, l (rationalUpperUnipotent a) = s a.val) →
  ∀ {X : Type w} [NormedAddCommGroup X] [NormedSpace ℂ X] (H : X → C(E, ℂ)) (W : Set X)
    (ν₀ : X), W ∈ 𝓝 ν₀ → IsHolomorphicOn 𝓘(ℂ, X) H W →
    (∀ ν ∈ W, ∀ (a : upperUnipotent r K) (x : E),
      H ν (l (rationalUpperUnipotent a) * x) = H ν x) →
    ∀ {L : Filter X} {F : X → E → ℂ}, L ≤ 𝓝 ν₀ → (∀ᶠ ν in L, F ν = H ν) →
    ∀ g : E, Tendsto (fun ν => borelConstantTerm U (F ν) g) L
      (𝓝 (borelConstantTerm U (H ν₀) g))

theorem borelConstantTerm_holomorphicLimit (U : UnipotentLiftFamily p s)
    (l : upperUnipotent r (Adeles K) →* E) (μ : @Measure (Adeles K) (borel (Adeles K))) :
    BorelConstantTermHolomorphicLimit.{u, v, w} U l μ := by
  intro hμ hc hl hlrat X _ _ H W ν₀ hW hH hHrat L F hL hF g
  have hd := borelConstantTerm_preservesHolomorphy.{u, v, w} U l μ hμ hc hl hlrat H W hH hHrat g
  refine (((hd.differentiableAt hW).continuousAt.tendsto).mono_left hL).congr' ?_
  filter_upwards [hF] with ν hν
  rw [hν]

end Langlands.Covering.GenuineAutomorphic

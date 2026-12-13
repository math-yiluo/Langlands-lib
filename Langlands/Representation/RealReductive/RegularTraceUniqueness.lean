import Langlands.Representation.Archimedean.HarishChandraDistributionUniqueness
import Langlands.Representation.RealReductive.AdmissibleTraceRoundTrip
import Langlands.Representation.RealReductive.GeneralizedTraceCharacter

/-! # Proportionality of traces from the regular set -/

noncomputable section

open MeasureTheory Set TopologicalSpace Langlands.Analysis Langlands.Analysis.OperatorIdeals
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.Algebra
open scoped ContDiff Distributions Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

open private RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff from
  Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {π σ : HilbertRepresentation.{v, w} G}

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "Test" => ManifoldTestFunction I G
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup I ∞ G := R.lieGroup ∞
private local instance : LieGroup I (minSmoothness ℝ 3) G := R.lieGroup _

/-- On a connected group, minimal generalized fixed dimension implies
nonvanishing of the first discriminant coefficient. -/
theorem RealReductiveGroup.isRegular_of_isHarishChandraRegular [ConnectedSpace G]
    {g : G} (hg : IsHarishChandraRegular I g) : R.IsRegular g := by
  have key : ∀ (inst : DecidablePred fun j =>
      ∃ x ∈ connectedComponent (1 : G), R.weylDiscriminantCoefficients x j ≠ 0)
      (h : ∃ j, ∃ x ∈ connectedComponent (1 : G), R.weylDiscriminantCoefficients x j ≠ 0),
      R.weylDiscriminantCoefficients g (@Nat.find _ inst h) ≠ 0 := by
    intro inst h
    have hne : R.weylDiscriminantCoefficients g (adjointGeneralizedFixedDimension I g) ≠ 0 := by
      rw [RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff R,
        adjointGeneralizedFixedDimension_eq_natTrailingDegree]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (LinearMap.charpoly_monic _).ne_zero
    suffices @Nat.find _ inst h = adjointGeneralizedFixedDimension I g by rwa [this]
    apply le_antisymm
    · exact Nat.find_min' h ⟨g, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, hne⟩
    obtain ⟨x, _, hx⟩ := Nat.find_spec h
    apply (hg x).trans
    rw [adjointGeneralizedFixedDimension_eq_natTrailingDegree]
    exact Polynomial.natTrailingDegree_le_of_ne_zero
      (by rwa [← RealReductiveGroup.weylDiscriminantCoefficients_eq_coeff R])
  exact key _ _

private theorem invariant_sub_smul {T S : Test →ₗ[ℂ] ℂ}
    (hT : IsConjugationInvariantDistribution I T) (hS : IsConjugationInvariantDistribution I S)
    (c : ℂ) : IsConjugationInvariantDistribution I (T - c • S) := by
  refine ⟨?_, fun g f => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, hT.2, hS.2]⟩
  intro x L hL hx
  obtain ⟨n, a, ha, hn⟩ := hT.1 x L hL hx
  obtain ⟨m, b, hb, hm⟩ := hS.1 x L hL hx
  refine ⟨n + m, a + ‖c‖ * b, by positivity, fun f hf => ?_⟩
  let p := fun j => ManifoldTestFunction.chartDerivativeSup I x L j f
  have hmono (k : ℕ) (hk : k ≤ n + m) :
      ∑ j ∈ Finset.range (k+1), p j ≤ ∑ j ∈ Finset.range (n+m+1), p j :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hk))
      (fun j _ _ => ManifoldTestFunction.chartDerivativeSup_nonneg I x L j f)
  change ‖T f - c • S f‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, add_mul, mul_assoc]
  exact add_le_add ((hn f hf).trans (mul_le_mul_of_nonneg_left (hmono n (by omega)) ha))
    (mul_le_mul_of_nonneg_left ((hm f hf).trans
      (mul_le_mul_of_nonneg_left (hmono m (by omega)) hb)) (norm_nonneg _))

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]

/-- Proportionality of the traces of all integrated tests with trivial split character. -/
def HasProportionalTrace (R : RealReductiveGroup A G) (π σ : HilbertRepresentation.{v, w} G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (c : ℂ) : Prop :=
  ∀ f : TestFunction R 1, operatorTrace (integratedOperator σ μ f) =
    c * operatorTrace (integratedOperator π μ f)

set_option backward.isDefEq.respectTransparency false in
private theorem trace_test (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (h : HasGlobalCharacter R π (μ.map (R.fullSliceEquiv h₀))) (f : Test) :
    h.manifoldTrace f = operatorTrace (integratedOperator π μ (R.fullSliceTestEquiv (χ := 1) h₀ hs f)) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : (μ.map (R.fullSliceEquiv h₀)).IsHaarMeasure := h.1
  rw [(h.manifoldTrace_apply f).2]
  exact congrArg operatorTrace (ContinuousLinearMap.ext fun v =>
    (R.integratedOperator_fullSliceTestEquiv h₀ hs μ π f v).symm)

variable [ConnectedSpace G]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- On a connected full slice, proportional regular trace densities and
a common infinitesimal character give proportional traces on all tests.
The second module may have generalized central character. -/
theorem hasProportionalTrace_of_regular
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hπ : IsAdmissibleLC π.action R.maximalCompact)
    (hσ : IsAdmissibleLC σ.action R.maximalCompact)
    {a b : ℝ} (ha : HasKTypeMultiplicityBound R π a) (hb : HasKTypeMultiplicityBound R σ b)
    {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ξ)
    (hgen : HasGeneralizedInfinitesimalCharacter R σ ξ)
    {Θ Φ : G → ℂ} (hΘ : IsLocalRegularTraceDensity π 1 μ Θ)
    (hΦ : IsLocalRegularTraceDensity σ 1 μ Φ) (c : ℂ)
    (he : ∀ g : G, R.IsRegular g → Φ g = c * Θ g) : HasProportionalTrace R π σ μ c := by
  let := R.t2Space
  let := R.secondCountableTopology
  let m := μ.map (R.fullSliceEquiv h₀)
  let : m.IsHaarMeasure := (R.fullSliceEquiv h₀).isHaarMeasure_map μ
  have p := (globalCharacter A G R hR π a hπ ha m μ).1
  have s := (globalCharacter A G R hR σ b hσ hb m μ).1
  let D := s.manifoldTrace - c • p.manifoldTrace
  have hc := R.isHarishChandraClass hR
  let z := harishChandraCasimir I hc
  have hz := harishChandraCasimir_mem_center I hc
  have hd : IsHarishChandraCasimirEigenDistribution I hc D
      (R.expChartCentralCharacter ξ ⟨z, hz⟩) := by
    refine ⟨invariant_sub_smul s.isConjugationInvariantDistribution_manifoldTrace
      p.isConjugationInvariantDistribution_manifoldTrace c, fun f => ?_⟩
    have hp := p.hasDistributionCentralCharacter_manifoldTrace hR h₀ hs hπ ξ hξ ⟨z, hz⟩ f
    have hq := s.hasDistributionCentralCharacter_of_generalized hR h₀ hs hσ hgen ⟨z, hz⟩ f
    change s.manifoldTrace (leftRegularTestEnvelopingAction I z f) -
      c * p.manifoldTrace (leftRegularTestEnvelopingAction I z f) =
      _ * (s.manifoldTrace f - c * p.manifoldTrace f)
    rw [hq, hp]
    ring
  have hloc : ManifoldDistributionIsLocallyVanishingOn I D {g | IsHarishChandraRegular I g} := by
    intro x hx
    have hx' := R.isRegular_of_isHarishChandraRegular hx
    obtain ⟨U, hU, hUr, hu⟩ := hΘ.2 x hx'
    obtain ⟨V, hV, _, hv⟩ := hΦ.2 x hx'
    refine ⟨U ⊓ V, ⟨hU, hV⟩, fun f hf => ?_⟩
    let t := R.fullSliceTestEquiv (χ := 1) h₀ hs f
    have ht : tsupport t.val ⊆ U := fun _ h => (hf h).1
    have ht' : tsupport t.val ⊆ V := fun _ h => (hf h).2
    have hu' := ((hasTraceOn_iff_integratedOperator π μ t _).mp (hu t ht).2).2
    have hv' := ((hasTraceOn_iff_integratedOperator σ μ t _).mp (hv t ht').2).2
    change s.manifoldTrace f - c * p.manifoldTrace f = 0
    rw [sub_eq_zero, trace_test h₀ hs s, trace_test h₀ hs p, hv', hu', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    by_cases h : (g : G) ∈ tsupport t.val
    · rw [he g (hUr (ht h))]
      ring
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul, zero_mul, mul_zero]
  have hzD := hd.eq_zero_of_vanishingOn_regular I hc m (hloc.isVanishingOn I)
  intro t
  obtain ⟨f, rfl⟩ := (R.fullSliceTestEquiv (χ := 1) h₀ hs).surjective t
  rw [← trace_test h₀ hs s, ← trace_test h₀ hs p]
  exact sub_eq_zero.mp (LinearMap.congr_fun hzD f)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The order of the wall stabilizer gives the trace multiplier on every test
for a translation off and back onto the wall. -/
theorem RealReductiveGroup.hasProportionalTrace_roundTrip
    {D F δ : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ D.Space]
    [FiniteDimensional ℂ F.Space] {ξ ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {n : ℕ}
    (h₀ : R.zeroGroup = ⊤) (hR : R.IsInnerType) (hs : R.lieSplitComponent = ⊥)
    (ν : Measure R.zeroGroup) [ν.IsHaarMeasure]
    (hup : R.IsAdmissibleHilbertTensoringImage π D δ ζ)
    (hdown : R.IsAdmissibleHilbertTensoringImage δ F σ ξ)
    (hadm : IsAdmissibleLC π.action R.maximalCompact)
    (hgen : (hilbertGKModule R π).IsFinitelyGenerated)
    {b : ℝ} (hb : HasKTypeMultiplicityBound R π b)
    (hξ : HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R π.toFrechet) ξ)
    {K : Type i} [Fintype K]
    (hdata : ∀ (g : G) (hg : R.IsRegular g),
      R.HasCartanRoundTripData (𝔱 := R.fixedSubalgebra g) K D F ξ ζ n g
        (R.isCartanSubalgebra_fixedSubalgebra_of_innerType hR hg)) :
    HasProportionalTrace R π σ ν (n : ℂ) := by
  obtain ⟨_, _, _, hΘ, _, hΦ, he⟩ := R.exists_localRegularTraceDensity_roundTrip
    h₀ hR hs 1 ν hup hdown hadm hgen hb hξ hdata
  have hb' := hdown.hasKTypeMultiplicityBound hup.1 (hup.hasKTypeMultiplicityBound hadm hb)
  exact hasProportionalTrace_of_regular hR h₀ hs hadm hdown.1 hb hb' hξ
    hdown.hasGeneralizedInfinitesimalCharacter hΘ hΦ _ he

end Langlands.RealReductive

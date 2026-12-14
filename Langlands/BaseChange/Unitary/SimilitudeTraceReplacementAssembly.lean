import Langlands.BaseChange.Unitary.SimilitudeCyclicExpansion
import Langlands.BaseChange.Unitary.SimilitudeRegularTorusRepresentatives
import Langlands.BaseChange.Unitary.SimilitudeSphericalCFunctionProof

/-! # From regular elementary tests to spherical trace replacement -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries MeasureTheory HarmonicAnalysis
open PrincipalSeries.CyclicBorelAction.NormComparison

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

namespace UnramifiedSimilitudeDatum

variable (D : UnramifiedSimilitudeDatum F (r + 1))
  {T₀ : TorusCoordinates D.base.principalSeriesBorel} {R₀ : RootData T₀}
  {T : TorusCoordinates D.upper.principalSeriesBorel} {R : RootData T}

/-- Equality of weighted sums on the regular elementary parameters at hyperspecial level. -/
def RegularTestAgreement {I J : Type*} [Fintype I] [Fintype J] (c : I → ℂ) (b : J → ℂ)
    (d : I → SchwartzBruhat D.base.G → ℂ) (e : J → SchwartzBruhat D.upper.G → ℂ)
    (hσ : Continuous D.action) : Prop :=
  ∀ (p : SimilitudeElementaryParameter D), p.IsRegular →
    ∀ (hoF : IsOpen (elementarySupport D.base.K p.leviF p.base.t.val 1))
      (hoL : IsOpen (elementarySupport D.upper.K p.leviL p.upper.t.val D.action)),
      ∑ i, c i * d i (elementaryFunction p D.base.K hoF) =
        ∑ j, b j * e j (twistedElementaryFunction p D.upper.K hσ hoL)

private theorem regular_of_sameCoset {G : Type*} [Group G] [TopologicalSpace G] {B : BorelData G}
    {U : TorusCoordinates B} {P : RootData U} {t u : B.borel.M}
    (h : SameTorusCoset B t u) (ht : IsRegularTorusPoint P t) : IsRegularTorusPoint P u := by
  have he : U.valuation (t⁻¹ * u) = 1 := by
    change t⁻¹ * u ∈ U.valuation.ker
    rw [U.ker_valuation]
    exact h
  rw [map_mul, map_inv, inv_mul_eq_one] at he
  rwa [IsRegularTorusPoint, ← he]

set_option maxHeartbeats 800000 in
theorem regularTestAgreement_apply
    (hR₀ : D.base.HasMatrixRootData T₀ R₀ (MonoidHom.id D.base.T) none)
    (hR : D.upper.HasMatrixRootData T R (MonoidHom.id D.upper.T) none)
    {I J : Type*} [Fintype I] [Fintype J] {c : I → ℂ} {b : J → ℂ}
    {d : I → SchwartzBruhat D.base.G → ℂ} {e : J → SchwartzBruhat D.upper.G → ℂ}
    {hσ : Continuous D.action} (h : D.RegularTestAgreement c b d e hσ)
    (t : D.upper.T) (ht : IsRegularTorusPoint R t) (hn : IsRegularTorusPoint R₀ (D.torusNorm t)) :
    ∑ i, c i * testValues D.base.principalSeriesBorel 1 (d i) (D.torusNorm t) =
      ∑ j, b j * testValues D.upper.principalSeriesBorel D.action (e j) t := by
  obtain ⟨p, hp, hb, hu⟩ := D.exists_regularParameter hR₀ hR t ht hn
  have hpt := regular_of_sameCoset hu ht
  have hpn := regular_of_sameCoset hb hn
  have he : D.torusNorm p.upper.t = p.base.t := by
    apply Subtype.ext
    apply D.baseChange_injective
    rw [D.baseChange_torusNorm, p.norm_eq]
  obtain ⟨_, _, hF⟩ := D.base.exists_elementaryTraceLevel hR₀ p.base.t hpn
  obtain ⟨_, _, hL, _⟩ := D.exists_twistedElementaryTraceLevel hR hR₀ p.upper.t hpt
    ((congrArg (fun y : D.base.T => IsRegularTorusPoint R₀ y) he).mpr hpn)
  have hoF : IsOpen (elementarySupport D.base.K p.leviF p.base.t.val 1) := by
    rw [p.leviF_eq_T hp]
    exact hF.isOpen_elementarySupport
  have hoL : IsOpen (elementarySupport D.upper.K p.leviL p.upper.t.val D.action) := by
    rw [p.leviL_eq_T hp]
    exact hL.isOpen_elementarySupport
  obtain ⟨h₁, e₁⟩ := p.elementaryFunction_eq_elementaryTest hp hoF
  obtain ⟨h₂, e₂⟩ := p.twistedElementaryFunction_eq_elementaryTest hp hσ hoL
  refine Eq.trans ?_ ((h p hp hoF hoL).trans ?_)
  · apply Finset.sum_congr rfl
    intro i _
    rw [testValues_eq_of_sameTorusCoset _ _ hb, e₁]
    unfold testValues
    erw [dite_eq_left h₁]
  apply Finset.sum_congr rfl
  intro j _
  rw [testValues_eq_of_sameTorusCoset _ _ hu, e₂]
  unfold testValues
  erw [dite_eq_left h₂]

end UnramifiedSimilitudeDatum

set_option maxHeartbeats 2400000 in
/-- Spherical replacement from elementary weights and ordinary spherical separation.
The twisted separation argument is applied to the canonical cyclic norm data. -/
theorem unramifiedSimilitudeSphericalTraceReplacement_of {n : ℕ} [NeZero n]
    (D : UnramifiedSimilitudeDatum F n) (hw : UnramifiedSimilitudeElementaryTraceWeights D)
    (hs : UnramifiedSimilitudeSphericalWeightSeparation D) :
    UnramifiedSimilitudeSphericalTraceReplacement D := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    have hc := unramifiedSimilitudeSphericalCFunction D
    obtain ⟨T₀, R₀, hq₀, hR₀⟩ := hw.1.1.1
    obtain ⟨T, R, hq, hR⟩ := hw.2.1.1
    have h2 : IsUnit (2 : D.extension.L) := by
      simpa only [map_ofNat] using (IsUnit.mk0 (2 : F) two_ne_zero).map (algebraMap F D.extension.L)
    have htw := D.normComparison.twistedSphericalSeparation_of_grading R R₀
      (D.upper.principalSeriesBorel_isLimitOfCompactSubgroups h2)
      (D.upper.principalSeriesBorel_isIwasawa h2).exists_mul_mem
      (fun a ha b hb => (D.upper.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq)
      D.continuous_action (D.exists_twistedElementaryTraceLevel hR hR₀)
      (D.elementaryTraceDensity_mul_halfModulus_norm R₀ hR₀)
      (D.upper.principalSeriesBorel_jacquetStatement h2)
      (hw.2.1.2 T R hq hR) (hs.2.1.2 T R hq hR) (D.hasCanonicalGrading h2)
    obtain ⟨z, hz, hn⟩ := D.exists_jointlyRegular hR₀ hR
    intro I J _ _ lower upper cF cL restricted generator hfi hli _ _ ha hF hL hσ traceF traceL he f φ hf
    refine replace_regular_traces (N := D.normComparison) hz hn (D.upper.sphericalEigenvalue φ)
      cF cL (fun i => traceF i) (fun j => traceL j) (fun i => traceF i f) (fun j => traceL j φ)
      ?_ ?_ (D.regularTestAgreement_apply hR₀ hR (hσ := hσ) he)
    · intro i
      by_cases hv : fixedVectors (lower i).ρ D.base.iwahori = ⊥
      · right
        refine ⟨?_, fun t _ h => D.base.ordinaryTest_zero_of_no_iwahori _ (hF i) hv hR₀ _ h⟩
        change Character.distribution D.base.normalizedHaar (lower i).ρ (hF i) f = 0
        rw [← twistedDistribution_one]
        exact D.base.sphericalTrace_zero_of_no_iwahori _ (hF i) 1 hv hf.1
      exact Or.inl (D.ordinaryExpansion_of_iwahori hR₀ hR (hw.1.1.2 T₀ R₀ hq₀ hR₀)
        (hs.1.1.2 T₀ R₀ hq₀ hR₀) (hc.1.1.2 T₀ R₀ hq₀ hR₀) _ (hF i) (hfi i) hv hf)
    intro j
    exact D.cyclicExpansion_or_zero hR₀ hR (hw.2.1.2 T R hq hR) (hs.2.1.2 T R hq hR)
      (hc.2.1.2 T R hq hR) htw (upper j).ρ (hli j) (hL j) (ha j) hf.2.1

end Langlands.BaseChange.Unitary

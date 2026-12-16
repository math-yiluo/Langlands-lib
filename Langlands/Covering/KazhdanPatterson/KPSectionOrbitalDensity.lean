import Langlands.Covering.KazhdanPatterson.KPSectionStarDifference
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.BaseChange.RegularCentralizer
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Extension of star matching from a dense set -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.Topology _root_.MeasureTheory _root_.MeasureTheory.Measure
open QuotientIntegration BaseChange JacquetLanglands HarmonicAnalysis Filter
open TraceFormula (orbitalIntegral twistedOrbitalIntegral)
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}
local notation "G" => GeneralLinear r F
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))

section Measures
variable [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]

private theorem compatible_orbit_measure {x : G} (hx : IsRegularSemisimple x)
    (ν : Measure (Q x)) (hν : ν.Regular) (hnz : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) :
    ∃ (μ : Measure G) (η : Measure (glCentralizer x)) (ν' : Measure (Q x)),
      μ.IsHaarMeasure ∧ η.IsHaarMeasure ∧ ∃ hiη : η.IsMulRightInvariant,
      letI := hiη
      IsCompatible (glCentralizer x) μ η ν' ∧ ∃ a : ℝ, 0 < a ∧ ν = ENNReal.ofReal a • ν' := by
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have hc : IsClosed (glCentralizer x : Set G) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (glCentralizer x) := hc.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer x) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let μ : Measure G := Measure.haar
  let η : Measure (glCentralizer x) := Measure.haar
  have : μ.IsHaarMeasure := inferInstance
  have : η.IsHaarMeasure := inferInstance
  have := generalLinear_isMulRightInvariant F r μ
  have : η.IsMulRightInvariant := ⟨fun t => by
    rw [show (· * t) = (t * ·) from funext fun s => glCentralizer_mul_comm hx s t, map_mul_left_eq_self]⟩
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : η.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure η
  obtain ⟨ν', hν'⟩ := compatibleMeasureExists (glCentralizer x) hc μ η
  have := hν'.regular
  exact ⟨μ, η, ν', inferInstance, inferInstance, inferInstance, hν',
    exists_pos_smul_eq_of_rightInvariant_quotient _ hc η ν ν' hnz hν'.nonzero hi hν'.right_invariant⟩

end Measures

/-- Matching for a single nonzero invariant regular measure on the centralizer quotient. -/
def HasKPSectionMatchedMeasure (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (f : G → ℂ) (ft : σ.Extension → ℂ) (x : G) (δ : σ.Extension) : Prop :=
  ∃ ν : Measure (Q x), ν ≠ 0 ∧ ν.Regular ∧
    (∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) ∧
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) * coverOrbitalIntegral σ x δ ν ft =
      (kpWeylDiscriminantFactor x : ℂ) * orbitalIntegral x ν f

variable [CharZero F] [NeZero n] (hn : (n : F) ≠ 0)
  (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
local notation "τ" => κ.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn κ H c

/-- It suffices to match on elements arbitrarily close to `x`, for one nonzero
regular invariant quotient measure at each such element. -/
theorem kpHeckeIntegralIdentity_of_frequently (f : SchwartzBruhat G)
    (ft : @SchwartzBruhat (τ).Extension D.topology) {x : G} (hx : IsRegularSemisimple (x ^ n))
    (h : ∃ᶠ y in 𝓝 x, HasKPSectionMatchedMeasure (τ) f ft y ((S) y)) :
    KPHeckeIntegralIdentity (τ) f ft x ((S) x) := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨g, hg⟩ := exists_kpSectionStarDifference hn κ H c D f ft hx
  intro ν hν hi
  rw [← sub_eq_zero, ← hg.self_of_nhds.2 ν]
  by_cases hnz : ν = 0
  · simp [hnz, orbitalIntegral, twistedOrbitalIntegral]
  obtain ⟨μ, η, ν', hμ, hη, hiη, hν', a, _, rfl⟩ :=
    compatible_orbit_measure (kpRegular_of_regular_pow hx) ν hν hnz hi
  suffices ho : orbitalIntegral x ν' g = 0 by
    unfold orbitalIntegral twistedOrbitalIntegral at ho ⊢
    rw [integral_smul_measure, ho, smul_zero]
  by_contra ho
  obtain ⟨U, hU, hxU, hne⟩ := (ordinaryOrbitalRegularNeighborhood F r g x
    (kpRegular_of_regular_pow hx) μ η ν' hν').2 ho
  obtain ⟨y, ⟨⟨ρ, hρ, hr, hit, he⟩, _, hgy⟩, hy⟩ :=
    ((h.and_eventually hg).and_eventually (hU.eventually_mem hxU)).exists
  obtain ⟨μy, ηy, ρ', hμy, hηy, hiηy, hρ', b, hb, hscale⟩ :=
    compatible_orbit_measure (hne y hy).1 ρ hr hρ hit
  have hny := (hne y hy).2 μy ηy ρ' hρ'
  have hzero := (hgy ρ).trans (sub_eq_zero.mpr he)
  unfold orbitalIntegral twistedOrbitalIntegral at hzero hny
  rw [hscale, integral_smul_measure, ENNReal.toReal_ofReal hb.le] at hzero
  exact smul_ne_zero hb.ne' hny hzero

end Langlands.KazhdanPatterson

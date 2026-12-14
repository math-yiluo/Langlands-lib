import Langlands.Covering.KazhdanPatterson.KPTraceFactoredPair
import Langlands.Covering.KazhdanPatterson.KPTraceStarReciprocity
import Langlands.Covering.KazhdanPatterson.KPTraceGoodPowers

/-! # The adelic orbit comparison at a regular elliptic power -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global Filter KTheory
open NormalizedTwoCocycle.Extension (inl)
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "X" => RationalGL K r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "A" => rootsOfUnity n K
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor

/-- The corrected coordinate at a place for a given sign coefficient. -/
def kpTraceStarCoordinate (x : X) (w : V) (a : A) : ((D).localCocycle w).Extension :=
  inl ((D).localCocycle w) (kpTraceDeterminantCorrection hζ c x w) *
    (inl ((D).localCocycle w) a * kpTraceLocalPower D x w)

variable (f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K w) → ℂ)
  (u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ)

/-- Archimedean matching with signs compatible with the rational splitting and finite stars. -/
def kpTraceInfiniteMatch : Prop :=
  ∀ x : X, IsRegularElliptic (x ^ n) → ∃ a : V → A, kpTraceStarFamily C x a ∧
    ∀ v : NumberField.InfinitePlace K, kpTracePlaceMatch D (.inr v) x
      (kpTraceStarCoordinate C x (.inr v) (a (.inr v))) (f (.inr v)) (u (.inr v))

theorem kpTraceInfiniteMatch.of_trivial_sign (hn : Odd n ∨ NumberField.IsTotallyComplex K)
    (hm : ∀ x : X, IsRegularElliptic (x ^ n) → ∀ v : NumberField.InfinitePlace K,
      kpTracePlaceMatch D (.inr v) x (kpTraceStarCoordinate C x (.inr v) 1) (f (.inr v)) (u (.inr v))) :
    kpTraceInfiniteMatch C f u := by
  intro x hx
  rcases hn with ho | hc
  · exact ⟨1, kpTraceStarFamily_of_odd C x ho, hm x hx⟩
  obtain ⟨a, ha, he⟩ := kpTraceStarFamily_of_elliptic C x hx
  refine ⟨a, ha, fun v => ?_⟩
  rw [he v (NumberField.IsTotallyComplex.isComplex v)]
  exact hm x hx v

omit [NumberField K] [NeZero n] in
private theorem coeff_pow (a : A) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

theorem kpTrace_good_power {x : X} (hx : IsRegularSemisimple (x ^ n)) :
    IsGoodCoverElement p (σ (scalar 1 * x ^ n)) := by
  rw [map_mul, map_pow, map_one, map_one]
  exact good_central_mul_rational_pow p (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D coeff_pow) hx (hσ x) (Subgroup.one_mem _)

set_option maxHeartbeats 1600000 in
/-- A factored pair matched at the finite and infinite places satisfies the projected orbit
condition of the finite trace comparison. -/
theorem kpTrace_star_orbit_comparison (hr : r ≠ 0)
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {F : H → ℂ} {U : M → ℂ} (ht : kpTraceFactoredPair D hr C.ε.val f u F U)
    (hf : ∀ v, kpTraceFiniteMatch C v (f (.inl v)) (u (.inl v)))
    (hi : kpTraceInfiniteMatch C f u) (x : X) (hx : IsRegularElliptic (x ^ n)) :
    letI := C.topology
    letI := C.group
    ∃ hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)),
      ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ,
        (∫ y, kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx.1 hg U y ∂b.orbital) =
          ∫ y, twistedOrbitFunction (MonoidHom.id _) (R x) F y ∂b.orbital := by
  let := C.topology
  let := C.group
  obtain ⟨a, ⟨z, hz, he, hj⟩, ha⟩ := hi x hx
  have hg := kpTrace_good_power C hx.1
  refine ⟨hg, kpTraceFactoredPair.orbit D σ hσ hr C.levels C.proj coeff_pow
    (kpRegular_of_regular_pow hx.1) hx.1 hg z hz ht ?_⟩
  rintro (v | v)
  · exact kpTraceFiniteMatch.to_place C v (hf v) hx.1 (hj v)
  · rw [he]
    exact ha v

end Langlands.KazhdanPatterson

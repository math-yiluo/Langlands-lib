import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarFactors
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbitComparison

/-! # Orbital matching for fixed-centre products with local star corrections -/
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl)
open _root_.MeasureTheory JacquetLanglands GeneralLinear Global TraceFormula BaseChange QuotientIntegration
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity NumberField
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

namespace KPTraceCoverData
open NormalizedTwoCocycle.Extension (projection projection_surjective projection_sectionMap sectionMap)

open private corrected_orbit finite_conj from Langlands.Covering.KazhdanPatterson.KPFixedCentreStarFactors

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)

local notation "P" => HeightOneSpectrum (𝓞 K)
local notation "G" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option quotPrecheck false
local notation "I" => KTheory.NumberFieldPlace K
local notation "B" => fun (x : RationalGL K r) (v : I) => baseChange K (KTheory.placeCompletion K v) r x
local notation "T" => fun (x : RationalGL K r) (v : I) => glCentralizer (B x v)
local notation "O" => fun (x : RationalGL K r) => ∀ v : I, LeftQuotient (T x v) → ℂ
local notation "D" => C.datum
local notation "ρ" => C.rationalLift
local notation "E" => (C.datum.cocycle.Extension ⧸ kpSplitCentreLift D)
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D ρ
local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "p" => kpNumberFieldAdelicProjection D
local notation "hρ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "L" => fun v : I => GeneralLinear r (KTheory.placeCompletion K v)
local notation "M" => fun v : I => (D).localCocycle v
local notation "j" => fun v : P =>
  (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
    (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm

/-- The correcting signs at infinity complete the finite signs to a reciprocal
family. The weighted identity is imposed pointwise on the conjugates. -/
def HasPointwiseInfiniteStarMatching (f : ∀ v : I, L v → ℂ) (u : ∀ v : I, (M v).Extension → ℂ) : Prop :=
  C.HasInfiniteStarMatching f u

/-- Weighted orbital matching at infinity with the rational power represented
by the same corrected lifts that give the finite stars. -/
def HasOrbitalInfiniteStarMatching (f : ∀ v : I, L v → ℂ) (u : ∀ v : I, (M v).Extension → ℂ) : Prop :=
  kpTraceInfiniteMatch C f u

/-- Pointwise matching with reciprocal signs suffices for orbital matching. -/
theorem HasPointwiseInfiniteStarMatching.orbital {f : ∀ v : I, L v → ℂ}
    {u : ∀ v : I, (M v).Extension → ℂ} (h : C.HasPointwiseInfiniteStarMatching f u) :
    C.HasOrbitalInfiniteStarMatching f u := by
  intro x hx
  obtain ⟨a,ha,he⟩ := h x hx
  refine ⟨kpTraceSignFamily x a, kpTraceStarFamily_of_product C x hx.1 a ha, ?_⟩
  intro w ν _ _
  unfold orbitalIntegral twistedOrbitalIntegral coverOrbitalIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have hy := (he w (Quotient.out y)).symm
  exact (congrArg (fun y₀ => (kpTraceInfiniteWeyl x w : ℂ) *
    twistedOrbitFunction (MonoidHom.id _) (B x (.inr w)) (f (.inr w)) y₀)
    (Quotient.out_eq y).symm).trans hy

set_option maxHeartbeats 4200000 in
theorem compare_of_test_products_of_orbital_matching (hr : 0 < r) {Y : Finset P}
    {f : ∀ v : I, L v → ℂ} {u : ∀ v : I, (M v).Extension → ℂ}
    (hm : C.HasFiniteMatching Y (fun v => f (.inl v)) (fun v => u (.inl v) ∘ (j v).symm))
    {v : P} (hv : v ∈ Y) (hi : C.HasOrbitalInfiniteStarMatching f u)
    (hf : ∀ v, Continuous (f v)) (hu : ∀ v, @Continuous _ _ (C.topology v) _ (u v)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
      {μ : Measure E} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      {ν : Measure G}, μ.map (kpSplitCentreQuotientProjection D hr.ne') = ν →
      ∀ (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ) {V U : ℂ},
      kpTraceFiniteExpansion Δ R ν s.cut V → kpTraceFiniteExpansion Γ ((q).comp ρ) μ t.cut U →
      kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε t.f →
      IsLinearProduct s.full f → IsCoverProduct D t.full u → U = V := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ μ _ _ ν hμ s t V U hV hU hanti hs ht
  refine C.compare_of_orbit_products hr hm hv hμ s t hV hU hanti (hs.support (.inl v)) ?_
  intro x hx
  obtain ⟨a, ⟨z, hz, hz', hfin⟩, he⟩ := hi x hx
  have hA (b : rootsOfUnity n K) : b ^ n = 1 := Subtype.ext b.property
  choose F hF hF' using fun v : I => corrected_orbit (M v) (C.proj v) hA (B x v)
    (kpTraceDeterminantCorrection hζ c x v) (a v) (z v) (hz' v) (hu v)
  let J : O x := fun v => twistedOrbitFunction (MonoidHom.id _) (B x v) (f v)
  have hJ (v : I) : Continuous (J v) := by
    rw [(leftQuotient_isOpenQuotientMap (T x v)).isQuotientMap.continuous_iff]
    exact (hf v).comp ((continuous_inv.mul continuous_const).mul continuous_id)
  refine ⟨F, J, ⟨?_, ?_⟩, ?_, hs.orbit hr x (fun v => (hJ v).measurable) (fun _ _ => rfl)⟩
  · intro w g
    refine ⟨?_, rfl⟩
    refine (hF' (.inl w) g).trans ?_
    exact congrArg (u (.inl w)) (finite_conj C w g _ _ (hfin w))
  · intro w ξ hξ htr
    refine Eq.trans ?_ (he w ξ hξ htr).symm
    refine congrArg (fun t => (kpTraceInfiniteWeyl (x ^ n) w : ℂ) * t) ?_
    unfold coverOrbitalIntegral
    apply integral_congr_ae
    filter_upwards with y
    refine (congrArg (F (.inr w)) (Quotient.out_eq y).symm).trans ?_
    refine (hF' (.inr w) (Quotient.out y)).trans ?_
    rw [hz']
    rfl
  · intro hg
    exact ht.orbit ρ C.levels C.proj hρ hr x hx.1 hg hz (fun v => (hF v).measurable) hF'

end KPTraceCoverData
end Langlands.KazhdanPatterson

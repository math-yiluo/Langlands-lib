import Langlands.Covering.KazhdanPatterson.KPTraceWeightedOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
import Langlands.Covering.KazhdanPatterson.KPTraceGoodDescent
import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent

/-! # Local orbital matching in the coordinates of the adelic cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula KTheory GlobalClassFieldTheory.Reciprocity NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Conjugation of the covering orbital integral through a change of cocycle coordinates. -/
theorem kpTrace_coverOrbitalIntegral_equiv {G A B : Type*} [Group G] [CommGroup A] [CommGroup B]
    {τ : CentralTwoCocycle G A} {κ : CentralTwoCocycle G B} (e : τ.Extension ≃* κ.Extension)
    (he : ∀ a, projection κ (e a) = projection τ a) (x : G) (z : τ.Extension)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x))) (u : τ.Extension → ℂ) :
    coverOrbitalIntegral κ x (e z) ν (u ∘ e.symm) = coverOrbitalIntegral τ x z ν u := by
  apply integral_congr_ae
  filter_upwards with a
  have h := sectionMap_inv_mul_mul_eq_of_projection κ (e (sectionMap τ (Quotient.out a))) (e z)
  rw [he, NormalizedTwoCocycle.Extension.projection_sectionMap] at h
  rw [Function.comp_apply, h, ← map_inv, ← map_mul, ← map_mul, MulEquiv.symm_apply_apply]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
local notation "V" => NumberFieldPlace K
local notation "L" => fun w => GeneralLinear r (placeCompletion K w)
local notation "B" => fun w => baseChange K (placeCompletion K w) r
local notation "X" => GeneralLinear r K

/-- The selected local equality with the same measure on the root centralizer quotient. -/
def kpTracePlaceMatch {A : Type*} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (w : V) (x : X) (z : (D.localCocycle w).Extension)
    (f : (L) w → ℂ) (u : (D.localCocycle w).Extension → ℂ) : Prop :=
  ∀ ν : Measure (LeftQuotient (glCentralizer ((B) w x))), ν.Regular →
    (∀ g, MeasurePreserving (rightTranslate _ g) ν ν) →
    (kpTracePlaceWeyl x w : ℂ) * orbitalIntegral ((B) w x) ν f =
      (kpTracePlaceWeyl (x ^ n) w : ℂ) * coverOrbitalIntegral (D.localCocycle w) ((B) w x) z ν u

variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.datum
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "xv" => baseChange K F r
local notation "star" => kpTwistedStarMap (kpFinitePlace_natCast_ne_zero v) κ H c

/-- Local matching for the pullback of a test in twisted coordinates to the adelic cocycle. -/
def kpTraceFiniteMatch (f : GeneralLinear r F → ℂ) (u : ((D).localCocycle (.inl v)).Extension → ℂ) :
    Prop := ∀ y : GeneralLinear r F, IsRegularSemisimple (y ^ n) →
      KPHeckeIntegralIdentity σ f (u ∘ (j).symm) y (star y)

set_option maxHeartbeats 800000 in
theorem kpTraceFiniteMatch.to_place {f : GeneralLinear r F → ℂ}
    {u : ((D).localCocycle (.inl v)).Extension → ℂ} (hm : kpTraceFiniteMatch C v f u)
    {x : X} (hx : IsRegularSemisimple (x ^ n)) {z : ((D).localCocycle (.inl v)).Extension}
    (hz : j z = star (xv x)) : kpTracePlaceMatch D (.inl v) x z f u := by
  intro ν hν ht
  have hr : IsRegularSemisimple (xv x ^ n) := by
    rw [← map_pow]
    exact isRegularSemisimple_baseChange hx
  have he := hm (xv x) hr ν hν ht
  rw [← hz, ← map_pow] at he
  have heq := kpTrace_coverOrbitalIntegral_equiv j
    (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v) (xv x) z ν u
  exact he.symm.trans (congrArg (fun t => (kpTracePlaceWeyl (x ^ n) (.inl v) : ℂ) * t) heq)

/-- Pull back a matched central average along the finite covering equivalence. -/
theorem kpTraceFiniteMatch.of_centralAverage
    [MeasurableSpace Fˣ] [MeasurableSpace (Subgroup.center (σ).Extension)]
    {μ : Measure Fˣ} {ν : Measure (Subgroup.center (σ).Extension)}
    {ω : Fˣ →* ℂˣ} {η : Subgroup.center (σ).Extension →* ℂˣ}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    {f : GeneralLinear r F → ℂ} {u : (σ).Extension → ℂ}
    (hm : AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κ H c ε μ ν ω f u)
    (hε : ∀ a, η ⟨NormalizedTwoCocycle.Extension.inl σ a, (σ).inl_mem_center a⟩ = ε.val a)
    (hω : ∀ (a : Fˣ) (h : scalarPowerLift σ n a ∈ Subgroup.center (σ).Extension), η ⟨_, h⟩ = ω a) :
    kpTraceFiniteMatch C v (glCentralAverage μ ω f) (centerAverage ν η u ∘ j) := by
  intro x hx
  have he : (centerAverage ν η u ∘ j) ∘ (j).symm = centerAverage ν η u := by
    funext y
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply]
  rw [he]
  exact hm η hε hω x hx

end Langlands.KazhdanPatterson

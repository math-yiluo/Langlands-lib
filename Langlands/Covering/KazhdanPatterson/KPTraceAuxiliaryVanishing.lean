import Langlands.Covering.KazhdanPatterson.KPTraceNonEllipticAverage
import Langlands.Covering.KazhdanPatterson.KPTraceCommutingEllipticity
import Langlands.Covering.KazhdanPatterson.KPTraceLocalCentre
import Langlands.Covering.KazhdanPatterson.KPTraceLocalComparison
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Parabolic.ContragredientReversal

/-! # Vanishing at the second auxiliary place -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

section Local

variable {k F : Type} [Field k] [CharZero k] [Field F] [Algebra k F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {r n : ℕ}
local notation "G" => GeneralLinear r F

/-- The orbital integrals at this place vanish on rational regular semisimple
classes whose powers fail to be regular elliptic over the ground field. -/
def kpTraceExceptionalZero (k : Type) [Field k] [Algebra k F] (n : ℕ) (f : G → ℂ) : Prop :=
  ∀ x : GeneralLinear r k, IsRegularSemisimple x → ¬ IsRegularElliptic (x ^ n) →
    kpTraceOrbitalZero (baseChange k F r x) f

variable [CharZero F] [NeZero n]
  {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
local notation "σ" => K.pointwiseMul (determinantTwist H c)
set_option maxHeartbeats 1000000
variable [MeasurableSpace (GeneralLinear r F)] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
variable [TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension]
  [MeasurableSpace (K.pointwiseMul (determinantTwist H c)).Extension]
variable {μ : Measure Fˣ} [IsFiniteMeasureOnCompacts μ]
  {μt : Measure (Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension)}
variable {ω : Fˣ →* ℂˣ} {P Q : Prop}
variable (d : KPComparisonPair (r := r) hn K H c ε μ μt ω P Q)

/-- If a rational element is elliptic locally but its power fails to be regular
elliptic globally, the power is singular locally. Otherwise the nonelliptic
vanishing hypothesis applies directly after averaging. -/
theorem KPComparisonPair.exceptionalZero (hr : 0 < r) (hq : Q)
    (hp : Continuous (projection σ)) (hω : Continuous ω)
    (η : Subgroup.center (σ).Extension →* ℂˣ)
    (hm : ∀ y : G, IsRegularSemisimple (y ^ n) →
      KPHeckeIntegralIdentity σ (glCentralAverage μ ω d.f) (centerAverage μt η d.ft) y
        (kpTwistedStarMap hn K H c y)) :
    kpTraceExceptionalZero k n (glCentralAverage μ ω d.f) := by
  intro x hx hpow
  by_cases he : IsRegularElliptic (baseChange k F r x)
  · exact kpTrace_singular_power hr σ hp (kpTwistedStarMap hn K H c)
      (projection_kpTwistedStarMap hn K H c) μ ω μt η d.f.locallyConstant d.f.hasCompactSupport
      d.ft.locallyConstant d.ft.hasCompactSupport (d.regular hq).2 hm _ he
      (kpTrace_singular_power_at_elliptic he hpow)
  · exact (d.elliptic (.inr hq)).1.glCentralAverage hr μ ω hω d.f.continuous
      d.f.hasCompactSupport _ (isRegularSemisimple_baseChange hx) he

omit [NeZero n] in
/-- At either auxiliary place matching also kills the covering average at
star images of nonelliptic elements whose powers are regular semisimple. -/
theorem KPComparisonPair.coverAverage_zero (hr : 0 < r) (haux : P ∨ Q) (hω : Continuous ω)
    (η : Subgroup.center (σ).Extension →* ℂˣ) {x : G} (hx : IsRegularSemisimple (x ^ n))
    (hne : ¬ IsRegularElliptic x)
    (hm : KPHeckeIntegralIdentity σ (glCentralAverage μ ω d.f) (centerAverage μt η d.ft) x
        (kpTwistedStarMap hn K H c x))
    (ν : Measure (LeftQuotient (glCentralizer x))) (hν : ν.Regular)
    (ht : ∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) :
    coverOrbitalIntegral σ x (kpTwistedStarMap hn K H c x) ν (centerAverage μt η d.ft) = 0 := by
  have hz := (d.elliptic haux).1.glCentralAverage hr μ ω hω d.f.continuous
    d.f.hasCompactSupport x (kpRegular_of_regular_pow hx) hne ν hν ht
  have he := hm ν hν ht
  rw [hz, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hx).ne')

end Local

section FinitePlace

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (c : ℤ)
    (hc : ∀ w : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
    (ρ : ∀ w : NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K)
    (hcoeff : ∀ (w : NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

set_option quotPrecheck false in
local notation "Fᵥ" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

include hcoeff in
set_option maxHeartbeats 1000000 in
/-- For a comparison pair at the second auxiliary place, the central character
of the admissible irreducible linear representation gives the required vanishing
without a choice of covering character in the conclusion. -/
theorem kpFinitePlace_exceptionalZero (hr : 0 < r)
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)
    [MeasurableSpace (GeneralLinear r Fᵥ)] [MeasurableSpace Fᵥˣ] [BorelSpace Fᵥˣ]
    [TopologicalSpace (σᵥ).Extension] [MeasurableSpace (σᵥ).Extension]
    (hp : Continuous (projection σᵥ))
    {W : Type} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ (GeneralLinear r Fᵥ) W)
    (hτ : IsAdmissible τ) (hi : τ.IsIrreducible)
    (ω : Fᵥˣ →* ℂˣ) (hcω : Classification.HasScalarCharacter τ GeneralLinear.scalar ω)
    (hω : ∀ ζ : rootsOfUnity n Fᵥ, ω (ζ : Fᵥˣ) = 1)
    {μ : Measure Fᵥˣ} [μ.IsHaarMeasure] {μt : Measure (Subgroup.center (σᵥ).Extension)}
    {P Q : Prop} (d : KPComparisonPair (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) μ μt ω P Q) (hq : Q) :
    kpTraceExceptionalZero K n (glCentralAverage μ ω d.f) := by
  have : CharZero Fᵥ := charZero_of_injective_algebraMap (algebraMap K Fᵥ).injective
  have := Parabolic.nontrivial_of_isIrreducible hi
  have ho := isOpen_ker_of_scalar_action τ hτ.1 GeneralLinear.scalar
    GeneralLinear.scalarContinuous.continuous ω hcω
  have hcont : Continuous ω := (isLocallyConstant_of_isOpen_character_ker ω ho).continuous
  obtain ⟨η, _, _, hm⟩ :=
    exists_kpFinitePlace_centerCharacter_matching hζ v c hc ρ hcoeff hr ε hε ω hω
  exact d.exceptionalZero hr hq hp hcont η (hm μ μt d.f d.ft d.matching)

end FinitePlace
end Langlands.KazhdanPatterson

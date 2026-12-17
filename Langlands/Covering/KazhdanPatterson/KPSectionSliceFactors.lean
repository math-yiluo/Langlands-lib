import Langlands.Covering.KazhdanPatterson.KPSectionSliceTensor
import Langlands.Covering.KazhdanPatterson.KPSectionOrbitFactorization

/-! # Local orbital factors of translated adelic tensors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (scalar)
open scoped NNReal Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "X" => RationalGL K r
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "P" => kpTraceCoverSplit D C.levels C.proj
local notation "E" => kpAdelicGLEval r
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin r) (kpNumberFieldIntegralRings w)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r
local notation "τ" => (D).localCocycle

local notation "Δ" => adelicDeterminantNormOneRational K r
local notation "Z" => twistedCentralizer (MonoidHom.id _)
local notation "Tensors" => ∀ w : V, (L) w → ℂ
local notation "Covers" => ∀ w : V, (τ w).Extension → ℂ
local notation "Measures" => fun x : X => ∀ w : V, Measure (LeftQuotient (Z ((B) w x)))

/-- The Weyl-normalized linear orbital integral for one split coordinate. -/
def kpSectionLinearFactor (x : X) (w : V) (m : Measure (LeftQuotient (Z ((B) w x))))
    (t : ℝ≥0ˣ) (f : (L) w → ℂ) : ℂ :=
  (kpTracePlaceWeyl x w : ℂ) * orbitalIntegral ((B) w x) m (kpSectionLinearSlice w t f)

/-- The corresponding factor on the lifted power orbit, with the root quotient measure. -/
def kpSectionCoverFactor (x : X) (w : V) (z : (τ w).Extension)
    (m : Measure (LeftQuotient (Z ((B) w x)))) (t : ℝ≥0ˣ) (u : (τ w).Extension → ℂ) : ℂ :=
  (kpTracePlaceWeyl (x ^ n) w : ℂ) *
    coverOrbitalIntegral (τ w) ((B) w x) z m (kpSectionCoverSlice C w t u)

variable (S : Finset (FinitePlace K)) (hr : r ≠ 0)
local notation "T" => kpSelectedCoverPlaces S

/-- Simultaneous factorization of the linear and cover orbit integrals at every
split coordinate. The same factors work for all tensors with the prescribed tail. -/
def KPSectionSliceFactors (x : X) (hx : IsRegularSemisimple (x ^ n))
    (z : (D).RestrictedLocalCovers) (ω : Measure (LeftQuotient (Z (R x))))
    (m : (Measures) x) (a : ℂ) : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  (∀ w ∈ T, m w ≠ 0 ∧ (m w).Regular ∧ ∀ g, MeasurePreserving (rightTranslate _ g) (m w) (m w)) ∧
  (∀ (t : ℝ≥0ˣ) (f : Tensors), (∀ w ∉ T, ∀ b, f w b = if b ∈ (I) w then 1 else 0) →
    (∫ y, twistedOrbitFunction (MonoidHom.id _) (R x)
      (fun g => linearTensor Q f (kpTraceNormSplit hr (t, g))) y ∂ω) =
        (∏ w ∈ T, kpSectionLinearFactor x w (m w) t (f w)) * a) ∧
  (∀ (t : ℝ≥0ˣ) (u : Covers), (D).IsGenuineLocalFactors C.ε.val⁻¹ u →
    (∀ w ∉ T, u w = kpTraceTailUnit D C.ε.val w) →
    (∫ y, kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx (kpTrace_good_power C hx)
      (fun g => (D).restrictedTensor u ((P hr hA).symm (t ^ n, g))) y ∂ω) =
        (∏ w ∈ T, kpSectionCoverFactor C x w (z w) (m w) t (u w)) * a)

set_option maxHeartbeats 1500000 in
/-- The cut can be taken arbitrarily large, independently of the geometric measures. -/
theorem exists_kpSectionSliceFactors [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {x : X} (hx : IsRegularSemisimple (x ^ n))
    (z : (D).RestrictedLocalCovers) (hz : (D).coverMap z = σ (x ^ n)) :
    ∃ S₀ : Finset (FinitePlace K), ∀ S ⊇ S₀,
    ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ,
      ∃ m a, KPSectionSliceFactors C S hr x hx z b.orbital m a := by
  have hx' := kpRegular_of_regular_pow hx
  obtain ⟨S₀,h₀⟩ := kpTraceTailAgreement_exists D hA C.ε.val hx z (by rw [hz,hσ])
  refine ⟨S₀ ∪ (kpTraceWeylSupport x hx' ∪ kpTraceWeylSupport (x ^ n) hx), ?_⟩
  intro S hS b
  obtain ⟨m,a,hm,ha⟩ := kpSectionOrbitFactorization S hr hx' b
  refine ⟨m,a,hm,?_,?_⟩
  · intro t f hf
    exact ha (fun w => twistedOrbitFunction (MonoidHom.id _) ((B) w x) (kpSectionLinearSlice w t (f w)))
      _ (kpSection_linear_slice_product n S hr x t f hf) x hx'
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans hS))
  · intro t u hg hu
    exact ha (fun w => kpTraceCoverOrbit (τ w) ((B) w x) (z w) (kpSectionCoverSlice C w t (u w)))
      _ (kpSection_cover_slice_product C S hr hx t z hz (h₀ S (Finset.subset_union_left.trans hS)) hg hu)
      (x ^ n) hx (Finset.subset_union_right.trans (Finset.subset_union_right.trans hS))

end Langlands.KazhdanPatterson

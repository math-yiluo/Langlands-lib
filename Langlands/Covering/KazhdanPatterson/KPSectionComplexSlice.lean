import Langlands.Covering.KazhdanPatterson.KPSectionSliceTensor
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPTraceCentralTermSum
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.GeneralLinearConjugationInduction

/-! # Matching split translates of complex radial powers -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.KazhdanPatterson
open KTheory NumberField BaseChange TraceFormula QuotientIntegration JacquetLanglands Global
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.Analysis
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (sectionMap)
open scoped NNReal Classical Matrix.Norms.Operator CompactlySupported
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open private positiveUnitRoot from Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry

private theorem orbital_transport {Y : Type*} [Group Y] [TopologicalSpace Y] {x z : Y}
    (hz : z ∈ Subgroup.center Y) (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) x)))
    (f : Y → ℂ) :
    orbitalIntegral (z * x) (transportOrbitalMeasure (kpTrace_centralizer_mul z x hz).symm ν) f =
      orbitalIntegral x ν (fun g => f (z * g)) := by
  have he {T U : Subgroup Y} (h : T = U) (μ : Measure (LeftQuotient T)) (F : LeftQuotient T → ℂ)
      (G : LeftQuotient U → ℂ) (hg : ∀ y, G (Quotient.mk _ y) = F (Quotient.mk _ y)) :
      (∫ q, G q ∂transportOrbitalMeasure h μ) = ∫ q, F q ∂μ := by
    subst U
    apply integral_congr_ae
    filter_upwards with q
    induction q using Quotient.inductionOn with
    | h y => exact hg y
  apply he (kpTrace_centralizer_mul z x hz).symm ν
  intro y
  rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply, ← mul_assoc,
    Subgroup.mem_center_iff.mp hz y⁻¹, mul_assoc, mul_assoc, mul_assoc]

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)

/-- The split coordinate is a central matrix at every place. -/
theorem kpSectionScalar_mem_center (r : ℕ) (w : KTheory.NumberFieldPlace K) (t : ℝ≥0ˣ) :
    kpSectionScalar r w t ∈ Subgroup.center (GeneralLinear r (placeCompletion K w)) := by
  let a := PositiveRealIdeles.full K (positiveUnitRoot (Module.finrank ℚ K * r) t)
  change Matrix.GeneralLinearGroup.map (kpAdeleEval w) (Matrix.GeneralLinearGroup.scalar (Fin r) a) ∈ _
  rw [Matrix.GeneralLinearGroup.map_scalar]
  exact (scalarToCenter _).property

open KPArchRadial KPArchRadial.ComplexPlace
variable {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
local notation "w" => (Sum.inr v : KTheory.NumberFieldPlace K)
local notation "L" => Langlands.GeneralLinear r (KTheory.placeCompletion K w)
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "X" => Langlands.GeneralLinear r K
local notation "B" => baseChange K (KTheory.placeCompletion K w) r
local notation "S" => C.datum.localCocycle w
local notation "e" => linearModel hv r
local notation "s" => kpSectionScalar r w

private theorem cover_translate (t : ℝ≥0ˣ) (f : G → ℂ) :
    kpSectionCoverSlice C w t (coverTest hv C f) =
      coverTest hv C (fun g => f (e (s t) ^ n * g)) := by
  funext g
  have hp : ComplexPlace.project hv C (sectionMap S (s t)) = e (s t) := rfl
  rw [kpSectionCoverSlice, kpNthPowerLift, coverTest, coverTest, map_mul, phase_power,
    one_mul, map_mul, map_pow, hp]

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]
local notation "PowTest" => compactlySupportedMulConvolutionPowers μ

/-- The trivial-sign complex matching condition holds on every split slice. -/
theorem kpSection_complex_slice_match (R : ℝ) (j : ℕ) (x : X) (hx : IsRegularSemisimple (x ^ n))
    (t : ℝ≥0ˣ) : kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
      (kpSectionLinearSlice w t (linearPower hv μ n R j))
      (kpSectionCoverSlice C w t (coverPower hv C μ R j)) := by
  have hs := kpSectionScalar_mem_center r w t
  have hc (g : G) : Commute (e (s t)) g := by
    obtain ⟨y,rfl⟩ := (e).surjective g
    exact (show Commute (s t) y from (Subgroup.mem_center_iff.mp hs y).symm).map (e)
  obtain ⟨a,ha⟩ : ∃ a : ℂˣ, scalar a = e (s t) := by
    have h : e (s t) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => (hc g).symm.eq
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
    exact h
  have hr : IsRegularSemisimple (e (s t * B x) ^ n) := by
    rw [map_mul, (hc _).mul_pow, ← ha, ← map_pow]
    exact isRegularSemisimple_scalar_mul (regular_linearModel hv x hx) _
  obtain ⟨p,d,hp,hd⟩ := diagonalize_regular_power _ hr
  intro ν hν hi
  let hZ := (kpTrace_centralizer_mul (s t) (B x) hs).symm
  have := transportOrbitalMeasure_regular hZ hν
  have h := radial_powers_orbital (e) (s t * B x) p hp μ (NeZero.pos n) hd
    (transportOrbitalMeasure hZ ν) (transportOrbitalMeasure_right hZ hi) R j
  have hw : weylDiscriminant (e (s t * B x)) = weylDiscriminant (e (B x)) := by
    rw [map_mul, ← ha, weylDiscriminant_scalar_mul]
  have hw' : weylDiscriminant (e (s t * B x) ^ n) = weylDiscriminant (e (B x) ^ n) := by
    rw [map_mul, (hc _).mul_pow, ← ha, ← map_pow, weylDiscriminant_scalar_mul]
  rw [hw, hw', orbital_transport hs ν, orbital_transport hs ν] at h
  rw [weyl_linearModel hv r, weyl_linearModel hv r, map_pow, map_pow,
    coverPower, cover_translate, coverIntegral_eq]
  refine h.trans ?_
  rw [mul_left_comm]
  congr 1
  rw [orbitalIntegral, twistedOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  induction z using Quotient.inductionOn with
  | h y =>
    rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, map_mul (e) (s t), (hc _).mul_pow]

/-- All infinite factors of the two families match after the paired split translations. -/
def KPSectionInfiniteSlices
    (f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K i) → ℂ)
    (u : ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ) : Prop :=
  ∀ x : X, IsRegularSemisimple (x ^ n) → ∀ t (i : NumberField.InfinitePlace K),
    kpTracePlaceMatch C.datum (.inr i) x (kpTraceStarCoordinate C x (.inr i) 1)
      (kpSectionLinearSlice (.inr i) t (f (.inr i))) (kpSectionCoverSlice C (.inr i) t (u (.inr i)))

theorem kpSectionInfiniteSlices_of_archPowerFactors [IsTotallyComplex K]
    (R : NumberField.InfinitePlace K → ℝ) (j : ℕ)
    {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K i) → ℂ}
    {u : ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ}
    (h : HasArchPowerFactors C μ R j f u) : KPSectionInfiniteSlices C f u := by
  intro x hx t i
  rw [h.1 i, h.2 i]
  exact kpSection_complex_slice_match C (IsTotallyComplex.isComplex i) μ (R i) j x hx t

end Langlands.KazhdanPatterson

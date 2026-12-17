import Langlands.Covering.KazhdanPatterson.KPArchComplexPowerMatch
import Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage

/-! # Complex orbital matching along a local scalar orbit -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6144
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.GeneralLinear Langlands.Analysis
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported
open private scalar_translate from Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

section Transfer
variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {r : ℕ}
local notation "G" => Langlands.GeneralLinear r F

/-- Equality of two weighted orbital integrals for all translates of the
functions by a common central scalar, using the same quotient measure. -/
def HasScalarOrbitalTransfer (x : G) (d d' : ℂ) (f g : G → ℂ) : Prop :=
  ∀ (a : Fˣ) (ν : Measure (LeftQuotient (glCentralizer x))), ν.Regular →
    (∀ y, MeasurePreserving (rightTranslate _ y) ν ν) →
    d * orbitalIntegral x ν (fun z => f (scalar a * z)) =
      d' * orbitalIntegral x ν (fun z => g (scalar a * z))

/-- It suffices to verify the identity on the translated elements. -/
theorem HasScalarOrbitalTransfer.of_translate {x : G} {d d' : ℂ} {f g : G → ℂ}
    (h : ∀ (a : Fˣ) (ν : Measure (LeftQuotient (glCentralizer (scalar a * x)))), ν.Regular →
      (∀ y, MeasurePreserving (rightTranslate _ y) ν ν) →
      d * orbitalIntegral (scalar a * x) ν f = d' * orbitalIntegral (scalar a * x) ν g) :
    HasScalarOrbitalTransfer x d d' f g := by
  intro a ν hν hi
  have e : glCentralizer x = glCentralizer (scalar a * x) :=
    (kpTrace_centralizer_mul _ x (scalarToCenter a).property).symm
  rw [scalar_translate x a ν e f, scalar_translate x a ν e g]
  exact h a _ (transportOrbitalMeasure_regular e hν) (transportOrbitalMeasure_right e hi)
end Transfer

namespace ComplexPlace
variable {K : Type} [Field K] [NumberField K] {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
  {r : ℕ} [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ] (n : ℕ) [NeZero n]
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => Langlands.GeneralLinear r F
local notation "X" => Langlands.GeneralLinear r K
local notation "B" => baseChange K F r
local notation "e" => linearModel hv r

private instance : SecondCountableTopology (Langlands.GeneralLinear r ℂ) :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- Pull the complex target convolution power back along the local power map.
The normalization is the one in `coverPower`. -/
def targetPowerPullback (R : ℝ) (j : ℕ) (g : L) : ℂ :=
  ((n : ℂ) ^ r)⁻¹ ^ j * compactlySupportedMulConvolutionPowers μ (radialTarget r R) j (e g ^ n)

/-- Complex matching persists when translating the source and the power
pullback of the target by any common scalar of the completion. -/
theorem powers_scalar_transfer (R : ℝ) (j : ℕ) (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    HasScalarOrbitalTransfer (B x) (kpTracePlaceWeyl x w) (kpTracePlaceWeyl (x ^ n) w)
      (linearPower hv μ n R j) (targetPowerPullback hv μ n R j) := by
  apply HasScalarOrbitalTransfer.of_translate
  intro a ν hν hi
  let φ := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toRingHom
  let b := Units.map φ.toMonoidHom a
  have he : e (scalar a) = scalar b := Matrix.GeneralLinearGroup.map_scalar φ a
  have hp : e (scalar a * B x) ^ n = scalar (b ^ n) * e (B x) ^ n := by
    rw [map_mul,he, (show Commute (scalar b) (e (B x)) from
      Matrix.GeneralLinearGroup.scalar_commute _ _).mul_pow, map_pow]
  have hreg : IsRegularSemisimple (e (scalar a * B x) ^ n) := by
    rw [hp]
    exact isRegularSemisimple_scalar_mul (regular_linearModel hv x hx) _
  obtain ⟨p,t,hp',ht⟩ := diagonalize_regular_power _ hreg
  have h := radial_powers_orbital (e) (scalar a * B x) p hp' μ (NeZero.pos n) ht ν hi R j
  rw [hp,weylDiscriminant_scalar_mul, map_mul,he,weylDiscriminant_scalar_mul] at h
  rw [weyl_linearModel hv r,weyl_linearModel hv r,map_pow,map_pow]
  refine h.trans ?_
  rw [mul_left_comm]
  congr 1
  rw [orbitalIntegral,twistedOrbitalIntegral,orbitalIntegral,twistedOrbitalIntegral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  induction z using Quotient.inductionOn with
  | h y => rfl

end ComplexPlace
end Langlands.KazhdanPatterson.KPArchRadial

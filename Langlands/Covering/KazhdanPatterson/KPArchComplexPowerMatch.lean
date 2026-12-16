import Langlands.Covering.KazhdanPatterson.KPArchComplexCoordinates
import Langlands.Covering.KazhdanPatterson.KPArchComplexOrbital
import Langlands.BaseChange.WeylTorusConjugatorHeight

/-! # Matching convolution powers at complex places in arbitrary rank -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
open KTheory NumberField BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.GeneralLinear Langlands.GeneralLinear.Iwasawa Langlands.Analysis
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped Classical Matrix.Norms.Operator CompactlySupported
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {r n : ℕ}
local notation "G" => Langlands.GeneralLinear r ℂ

/-- Diagonalize the regular power first, then use commutation with the power. -/
theorem diagonalize_regular_power (g : G) (hg : IsRegularSemisimple (g ^ n)) :
    ∃ (p : G) (a : Fin r → ℂˣ), p⁻¹ * g * p = diagonalUnits a ∧ Function.Injective (a ^ n) := by
  obtain ⟨u,d,hd,hu⟩ := WeylTorus.exists_mul_eq_diagonal_mul (g ^ n).val hg (IsAlgClosed.splits _)
  let b := u * g * u⁻¹
  have hb : (b ^ n).val = Matrix.diagonal d := by
    unfold b
    rw [_root_.conj_pow]
    change u.val * (g ^ n).val * u⁻¹.val = Matrix.diagonal d
    rw [hu, mul_assoc, Units.mul_inv, mul_one]
  have hcomm : b.val * Matrix.diagonal d = Matrix.diagonal d * b.val := by
    rw [← hb]
    exact congrArg Units.val ((Commute.refl b).pow_right n).eq
  have hdiag := WeylTorus.eq_diagonal_of_commute_diagonal hd hcomm
  obtain ⟨a,ha⟩ := (mem_complexDiagonal b).mpr hdiag
  rw [← ha, ← map_pow, diagonalUnits_val] at hb
  refine ⟨u⁻¹, a, by rw [inv_inv, ha], ?_⟩
  have h (i : Fin r) : ((a ^ n) i : ℂ) = d i := by
    simpa only [Matrix.diagonal_apply_eq] using congrArg (fun M => M i i) hb
  intro i j hij
  apply hd
  rw [← h i, ← h j, hij]

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => Langlands.GeneralLinear r F
local notation "X" => Langlands.GeneralLinear r K
local notation "B" => baseChange K F r
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "e" => linearModel hv r

open InfinitePlace.Completion in
omit [NeZero n] in
theorem regular_linearModel (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    IsRegularSemisimple (e (B x) ^ n) := by
  rw [← map_pow, ← map_pow]
  change (((x ^ n).val.map (algebraMap K v.Completion)).map
    (ringEquivComplexOfIsComplex hv).toRingHom).charpoly.Separable
  rw [Matrix.charpoly_map, Matrix.charpoly_map]
  exact Polynomial.Separable.map (Polynomial.Separable.map hx)

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

variable [MeasurableSpace (Langlands.GeneralLinear r ℂ)] [BorelSpace (Langlands.GeneralLinear r ℂ)]
  (μ : Measure (Langlands.GeneralLinear r ℂ)) [IsHaarMeasure μ]
local notation "PowTest" => compactlySupportedMulConvolutionPowers μ

/-- The linear test with `j+1` factors on the local linear group. -/
def linearPower (n : ℕ) [NeZero n] (R : ℝ) (j : ℕ) (g : L) : ℂ :=
  PowTest (radialSource r (NeZero.pos n) R) j (e g)

/-- The cover test, with one inverse dilation factor per convolution. -/
def coverPower (R : ℝ) (j : ℕ) : E → ℂ :=
  coverTest hv C (fun g => ((n : ℂ) ^ r)⁻¹ ^ j * PowTest (radialTarget r R) j g)

/-- Exact matching, on every class with regular `n`-th power, for every positive
convolution power and every choice of Haar measure on the complex matrix model. -/
theorem powers_match (R : ℝ) (j : ℕ) (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    kpTracePlaceMatch C.datum w x (kpTraceStarCoordinate C x w 1)
      (linearPower hv μ n R j) (coverPower hv C μ R j) := by
  obtain ⟨p,a,hp,ha⟩ := diagonalize_regular_power _ (regular_linearModel hv x hx)
  intro ν hν hi
  have h := radial_powers_orbital (e) (B x) p hp μ (NeZero.pos n) ha ν hi R j
  rw [weyl_linearModel hv r, weyl_linearModel hv r, map_pow, map_pow,
    coverPower, coverIntegral_eq]
  refine h.trans ?_
  rw [mul_left_comm]
  congr 1
  rw [orbitalIntegral, twistedOrbitalIntegral, orbitalIntegral, twistedOrbitalIntegral,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  induction z using Quotient.inductionOn with
  | h y => rfl

end Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace

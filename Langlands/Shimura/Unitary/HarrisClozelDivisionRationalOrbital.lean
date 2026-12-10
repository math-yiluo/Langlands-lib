import Langlands.Shimura.Unitary.HarrisClozelDivisionRationalPlaces
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Twisted orbital integrals of the Harris division group over `ℚ`

The isomorphism `divisionRationalAdelicEquiv D : G_d(𝔸_F) ≃ G_ℚ(𝔸_ℚ)` carries the twist of the
Harris division group to `divisionRationalAdelicTwist D`. It carries Haar measure on `G_d(𝔸_F)` to
`c` times Haar measure on `G_ℚ(𝔸_ℚ)`, for the positive constant `c = divisionRationalHaarScalar D`
(`map_haar_divisionRationalAdelicEquiv`). If the centralizer measures correspond under the
isomorphism and the quotient measures are compatible with the two Haar measures, then the twisted
orbital integral at `e x` of a function `f` on `G_ℚ(𝔸_ℚ)`, multiplied by `c`, is the twisted
orbital integral at `x` of `f ∘ e` (`twistedOrbitalIntegral_divisionRationalAdelicEquiv`), and the
two orbit functions are integrable together (`integrable_divisionRationalAdelicEquiv_iff`). -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D
local notation "AG" => AdelicGroupPoints F Gd
local notation "AQ" => AdelicGroupPoints ℚ GQ
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θQ" => divisionRationalAdelicTwist D

/-- The constant `c > 0` with `e_* μ_{G_d(𝔸_F)} = c μ_{G_ℚ(𝔸_ℚ)}` for the fixed Haar measures and
`e = divisionRationalAdelicEquiv D`. -/
def divisionRationalHaarScalar : ℝ≥0 :=
  haarScalarFactor (Measure.map (divisionRationalAdelicEquiv D) (haar : Measure AG))
    (haar : Measure AQ)

/-- The image of Haar measure on `G_d(𝔸_F)` is `divisionRationalHaarScalar D` times Haar measure on
`G_ℚ(𝔸_ℚ)`. -/
theorem map_haar_divisionRationalAdelicEquiv :
    Measure.map (divisionRationalAdelicEquiv D) (haar : Measure AG) =
      divisionRationalHaarScalar D • (haar : Measure AQ) :=
  isMulLeftInvariant_eq_smul _ _

theorem divisionRationalHaarScalar_pos : 0 < divisionRationalHaarScalar D :=
  haarScalarFactor_pos_of_isHaarMeasure _ _

/-- The quotient measure compatible with Haar measure on `G_ℚ(𝔸_ℚ)` and the image centralizer
measure is `c⁻¹` times the image of the quotient measure on `G_d(𝔸_F)`. -/
theorem eq_smul_map_twistedOrbitQuotientEquiv (x : AG)
    (μC : Measure (twistedCentralizer θ x)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible _ (haar : Measure AG) μC ν)
    (M : Measure (twistedCentralizer θQ (divisionRationalAdelicEquiv D x)))
    [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (hM : Measure.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x) μC = M)
    (ν' : Measure (LeftQuotient (twistedCentralizer θQ (divisionRationalAdelicEquiv D x))))
    (hν' : IsCompatible _ (haar : Measure AQ) M ν') :
    ν' = (divisionRationalHaarScalar D)⁻¹ • Measure.map (twistedOrbitQuotientEquiv
      (divisionRationalAdelicEquiv D) θ θQ (divisionRationalAdelicEquiv_involution D) x) ν := by
  subst hM
  have h₁ := isCompatible_map_twistedOrbit (divisionRationalAdelicEquiv D) θ θQ
    (divisionRationalAdelicEquiv_involution D) x (haar : Measure AG) μC ν hν
  have hc := (divisionRationalHaarScalar_pos D).ne'
  have ha : (haar : Measure AQ) = (divisionRationalHaarScalar D)⁻¹ •
      Measure.map (divisionRationalAdelicEquiv D) (haar : Measure AG) := by
    rw [map_haar_divisionRationalAdelicEquiv, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hcl : IsClosed (twistedCentralizer θQ (divisionRationalAdelicEquiv D x) :
      Set AQ) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul
      (continuous_divisionRationalAdelicTwist D)) continuous_const
  have h := IsCompatible.smul_eq_smul hcl h₁ hν' ha (b := 1) (one_smul _ _).symm
  rwa [one_smul] at h

/-- The orbit function at `e x` of `f` is integrable for `ν'` if and only if the orbit function at
`x` of `f ∘ e` is integrable for `ν`. -/
theorem integrable_divisionRationalAdelicEquiv_iff (x : AG)
    (μC : Measure (twistedCentralizer θ x)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible _ (haar : Measure AG) μC ν)
    (M : Measure (twistedCentralizer θQ (divisionRationalAdelicEquiv D x)))
    [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (hM : Measure.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x) μC = M)
    (ν' : Measure (LeftQuotient (twistedCentralizer θQ (divisionRationalAdelicEquiv D x))))
    (hν' : IsCompatible _ (haar : Measure AQ) M ν') (f : AQ → ℂ) :
    Integrable (twistedOrbitFunction θQ (divisionRationalAdelicEquiv D x) f) ν' ↔
      Integrable (twistedOrbitFunction θ x (f ∘ divisionRationalAdelicEquiv D)) ν := by
  have hc := (divisionRationalHaarScalar_pos D).ne'
  rw [eq_smul_map_twistedOrbitQuotientEquiv D x μC ν hν M hM ν' hν', ← (integrable_and_twistedOrbitalIntegral_map_equiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x ν f).1]
  constructor
  · intro h
    have h' := h.smul_measure_nnreal (c := divisionRationalHaarScalar D)
    rwa [smul_smul, mul_inv_cancel₀ hc, one_smul] at h'
  · exact fun h => h.smul_measure_nnreal

/-- **Change of variables to `G_ℚ(𝔸_ℚ)`.** Let `x ∈ G_d(𝔸_F)`, `μC` a right invariant measure on
the twisted centralizer of `x` and `ν` a quotient measure compatible with Haar measure and `μC`.
Let `M` be the image of `μC` on the twisted centralizer of `e x` and `ν'` a quotient measure
compatible with Haar measure on `G_ℚ(𝔸_ℚ)` and `M`. Then for every `f : G_ℚ(𝔸_ℚ) → ℂ`,
`c · TO_{e x}(f) = TO_x(f ∘ e)` with `c = divisionRationalHaarScalar D`. -/
theorem twistedOrbitalIntegral_divisionRationalAdelicEquiv (x : AG)
    (μC : Measure (twistedCentralizer θ x)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible _ (haar : Measure AG) μC ν)
    (M : Measure (twistedCentralizer θQ (divisionRationalAdelicEquiv D x)))
    [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (hM : Measure.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x) μC = M)
    (ν' : Measure (LeftQuotient (twistedCentralizer θQ (divisionRationalAdelicEquiv D x))))
    (hν' : IsCompatible _ (haar : Measure AQ) M ν') (f : AQ → ℂ) :
    (divisionRationalHaarScalar D : ℂ) *
        twistedOrbitalIntegral θQ (divisionRationalAdelicEquiv D x) ν' f =
      twistedOrbitalIntegral θ x ν (f ∘ divisionRationalAdelicEquiv D) := by
  have hc := (divisionRationalHaarScalar_pos D).ne'
  rw [← (integrable_and_twistedOrbitalIntegral_map_equiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x ν f).2,
    eq_smul_map_twistedOrbitQuotientEquiv D x μC ν hν M hM ν' hν']
  unfold twistedOrbitalIntegral
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, ← mul_assoc]
  have : (divisionRationalHaarScalar D : ℂ) * (((divisionRationalHaarScalar D)⁻¹ : ℝ≥0) : ℝ) = 1 := by
    rw [NNReal.coe_inv, Complex.ofReal_inv, mul_inv_cancel₀]
    exact_mod_cast hc
  rw [this, one_mul]

/-- The same change of variables for a function `φ` on `G_d(𝔸_F)`:
`TO_x(φ) = c · TO_{e x}(φ ∘ e⁻¹)`. -/
theorem twistedOrbitalIntegral_eq_divisionRationalAdelicEquiv (x : AG)
    (μC : Measure (twistedCentralizer θ x)) [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible _ (haar : Measure AG) μC ν)
    (M : Measure (twistedCentralizer θQ (divisionRationalAdelicEquiv D x)))
    [M.IsMulRightInvariant] [IsFiniteMeasureOnCompacts M] [M.IsOpenPosMeasure]
    (hM : Measure.map (twistedCentralizerEquiv (divisionRationalAdelicEquiv D) θ θQ
      (divisionRationalAdelicEquiv_involution D) x) μC = M)
    (ν' : Measure (LeftQuotient (twistedCentralizer θQ (divisionRationalAdelicEquiv D x))))
    (hν' : IsCompatible _ (haar : Measure AQ) M ν') (φ : AG → ℂ) :
    twistedOrbitalIntegral θ x ν φ =
      (divisionRationalHaarScalar D : ℂ) * twistedOrbitalIntegral θQ
        (divisionRationalAdelicEquiv D x) ν' (φ ∘ (divisionRationalAdelicEquiv D).symm) := by
  rw [twistedOrbitalIntegral_divisionRationalAdelicEquiv D x μC ν hν M hM ν' hν']
  congr 1
  funext z
  simp

end Langlands.Shimura.HarrisClozel

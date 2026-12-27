import Langlands.Endoscopy.EllipticSL2.RealConeHaar
import Langlands.Endoscopy.EllipticSL2.RealConeInterpolation

/-! # Real central transfer with measured Jordan orbits -/

noncomputable section
open scoped MatrixGroups QuadraticAlgebra Topology NNReal
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.Cone
attribute [local instance high] orbitMeasurable torusTopology
attribute [local instance] sl2_locallyCompact sl2_secondCountable orbitBorel
set_option autoImplicit false

variable {x ε : ℝ}

/-- A nonzero invariant measure on the centralizer quotient for a signed Jordan block. -/
structure JordanMeasure (hx : x ^ 2 = 1) (_he : ε ^ 2 = 1) where
  val : Measure (orbitQuotient (jordan hx ε))
  finite : IsFiniteMeasureOnCompacts val
  nonzero : NeZero val
  invariant : ∀ g : SL(2, ℝ), MeasurePreserving (rightTranslate _ g) val val

namespace JordanMeasure
variable {hx : x ^ 2 = 1} {he : ε ^ 2 = 1}

/-- Use a specified compatible quotient measure without changing its normalization. -/
def ofCompatible [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
    (hx : x ^ 2 = 1) (he : ε ^ 2 = 1) {μ : Measure (SL(2, ℝ))}
    {dc : Measure (orbitCentralizer (jordan hx ε))} [dc.IsMulRightInvariant]
    {ν : Measure (orbitQuotient (jordan hx ε))}
    (hν : IsCompatible (orbitCentralizer (jordan hx ε)) μ dc ν) : JordanMeasure hx he :=
  have : ν.Regular := hν.regular
  ⟨ν, inferInstance, ⟨hν.nonzero⟩, hν.right_invariant⟩

/-- The unit chart normalization of the quotient. -/
def normalized (hx : x ^ 2 = 1) (he : ε ^ 2 = 1) : JordanMeasure hx he := by
  let _ : MeasurableSpace (SL(2, ℝ)) := borel _
  have : BorelSpace (SL(2, ℝ)) := ⟨rfl⟩
  refine ⟨chartVolume hx ε, ?_, ?_, ?_⟩
  all_goals
    obtain ⟨_, _, _, hc⟩ := compatible_chartVolume hx he Measure.haar
  · have : (chartVolume hx ε).Regular := hc.regular
    infer_instance
  · exact ⟨hc.nonzero⟩
  · exact hc.right_invariant

variable (A : JordanMeasure hx he)

/-- Chart mass, viewed as a complex coefficient. -/
def scale : ℂ := ((quotientScale A.val : ℝ) : ℂ)

@[simp] theorem scale_normalized (hx : x ^ 2 = 1) (he : ε ^ 2 = 1) :
    (normalized hx he).scale = 1 := by
  change ((quotientScale (chartVolume hx ε) : ℝ) : ℂ) = 1
  rw [chartVolume_scale hx he, NNReal.coe_one, Complex.ofReal_one]

theorem scale_ne_zero : A.scale ≠ 0 := by
  have := A.finite
  have := A.nonzero
  exact Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr (quotientScale_pos he A.invariant).ne')

/-- Ordinary orbital integral over the left quotient. -/
def orbit (f : groupTests) : ℂ := orbitalIntegral (jordan hx ε) A.val f.val

theorem integrable (f : groupTests) :
    Integrable (twistedOrbitFunction (MonoidHom.id _) (jordan hx ε) f.val) A.val := by
  have := A.finite
  have := A.nonzero
  exact integrable_orbit he A.invariant f

theorem orbit_eq (f : groupTests) : A.orbit f = A.scale * form hx he f := by
  have := A.finite
  have := A.nonzero
  rw [orbit, orbitalIntegral_eq he A.invariant, Complex.real_smul, scale]

theorem orbit_div (f : groupTests) : A.orbit f / A.scale = form hx he f := by
  rw [orbit_eq, mul_div_cancel_left₀ _ A.scale_ne_zero]

end JordanMeasure

variable {d : ℝ} {z₀ : Torus d} (hz : z₀.val.val.im = 0)
  (A : JordanMeasure (re_sq hz) (by norm_num : (1 : ℝ) ^ 2 = 1))
  (B : JordanMeasure (re_sq hz) (by norm_num : (-1 : ℝ) ^ 2 = 1))

theorem signed_orbits (f : groupTests) :
    signed (re_sq hz) f = A.orbit f / A.scale - B.orbit f / B.scale := by
  rw [A.orbit_div, B.orbit_div]; rfl

/-- Two independently measured Jordan orbits paired with evaluation at the centre. -/
def orbitalEndpoint (p m c : ℂ) : groupTests ⊕ torusTests d → ℂ :=
  Sum.elim (fun f => p * A.orbit f + m * B.orbit f) (fun g => c * g.val z₀)

theorem orbitalEndpoint_eq (p m c : ℂ) :
    orbitalEndpoint hz A B p m c = endpoint hz (p * A.scale) (m * B.scale) c := by
  funext u
  cases u with
  | inl f => simp only [orbitalEndpoint, endpoint, Sum.elim_inl, JordanMeasure.orbit_eq, mul_assoc]
  | inr g => rfl

variable [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)

theorem testTransfer_orbits (f : groupTests) :
    (testTransfer μ dt L t f).val z₀ =
      factor μ dt L t * (A.orbit f / A.scale - B.orbit f / B.scale) := by
  rw [testTransfer_central μ dt L t f hz, signed_orbits hz A B]

theorem realTransfer_orbits (a : ℝˣ) (f : groupTests) :
    (realTransfer a μ dt t f).val z₀ = factor μ dt (normWeight d (a : ℝ) * Complex.I) t *
      (A.orbit f / A.scale - B.orbit f / B.scale) := by
  rw [realTransfer_central μ dt t a f hz, signed_orbits hz A B]

theorem orbital_interpolates_iff {S : Set (Torus d)} (hS : ∀ z ∈ S, z.val.val.im ≠ 0)
    (p m c : ℂ) :
    Interpolates (rows μ dt L t S) (orbitalEndpoint hz A B p m c) ↔
      p = c * factor μ dt L t / A.scale ∧ m = -(c * factor μ dt L t) / B.scale ∧
      (c = 0 ∨ z₀ ∈ closure S) := by
  rw [orbitalEndpoint_eq, interpolates_iff μ dt L t hS hz,
    eq_div_iff A.scale_ne_zero, eq_div_iff B.scale_ne_zero]

end Langlands.Endoscopy.EllipticSL2.RealSheets.Cone

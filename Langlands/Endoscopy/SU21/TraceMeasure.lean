import Langlands.Endoscopy.SU21.Coordinates
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.CharacterTransport
import Langlands.LocalField.ResidueNormalization
import Mathlib.MeasureTheory.Measure.Prod

/-! # Self-dual measure on the skew line and the trace quotient

AGIKMS §2.7, pp. 56–57. All measures on the skew line use its subtype topology.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root

namespace Langlands.Endoscopy.SU21

universe u v
variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- Scalar coordinates from a vector in the skew line. -/
def lineMap (δ : TraceZero F E) (x : F) : TraceZero F E :=
  ⟨algebraMap F E x * δ.val, by
    rw [Parameters.mem_traceZero, fieldInvolution_bar, map_mul,
      AlgEquiv.commutes, bar_traceZero, mul_neg, add_neg_cancel]⟩

/-- The addition map for the orthogonal sum under the trace pairing. -/
def traceSum (p : F × TraceZero F E) : E := algebraMap F E p.1 + p.2.val

variable [TopologicalSpace F] [TopologicalSpace E] [MeasurableSpace E]

/-- The positive Fourier kernel on the line. -/
def lineFourier (ψ : UnitaryAdditiveCharacter F) (dy : AdditiveHaarMeasure (TraceZero F E))
    (f : TraceZero F E → ℂ) (y : TraceZero F E) : ℂ :=
  ∫ t, ψ.complex (beta t y) * f t ∂dy.measure

/-- Self-duality with respect to `ψ(β(t,y))`, including absolute convergence. -/
def LineSelfDual (ψ : UnitaryAdditiveCharacter F) (dy : AdditiveHaarMeasure (TraceZero F E)) : Prop :=
  ∀ φ : SchwartzBruhat (TraceZero F E),
    (∀ y, Integrable (fun t => ψ.complex (beta t y) * φ t) dy.measure) ∧
    (∀ y, Integrable (fun t => ψ.complex (beta t y) * lineFourier ψ dy φ t) dy.measure) ∧
    ∀ y, lineFourier ψ dy (lineFourier ψ dy φ) y = φ (-y)

/-- Existence, normalization in scalar coordinates, and the quotient formula for `E₀`. -/
def TraceMeasureStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  letI := LocalFieldTopology.totallyDisconnectedSpace F
  letI := LocalFieldTopology.totallyDisconnectedSpace E
  ∀ (ψ : UnitaryAdditiveCharacter F) (dx : AdditiveHaarMeasure F), IsSelfDual ψ dx →
    (∃ dy : AdditiveHaarMeasure (TraceZero F E), LineSelfDual ψ dy) ∧
    ∀ dy : AdditiveHaarMeasure (TraceZero F E), LineSelfDual ψ dy →
      (∀ δ : TraceZero F E, δ ≠ 0 → dy.measure =
        ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E δ.val)) •
          dx.measure.map (lineMap δ)) ∧
      ∀ dz : AdditiveHaarMeasure E, IsSelfDual (ψ.tracePullback (E := E)) dz →
        dz.measure = ENNReal.ofReal
          (Real.sqrt (LocalField.residueNormalizedAbsoluteValue E 2)) •
            (dx.measure.prod dy.measure).map traceSum

end Langlands.Endoscopy.SU21

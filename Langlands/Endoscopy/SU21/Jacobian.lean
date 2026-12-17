import Langlands.Endoscopy.SU21.Bruhat
import Langlands.Endoscopy.TateRecovery
import Mathlib.MeasureTheory.Measure.Prod

/-! # Measure changes in the rank-one unitary intertwining integral -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.SU21

universe u v
variable {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E] [CharZero E]

/-- The first change, scaling the central variable. -/
def scalePair (p : Eˣ × TraceZero F E) : E × TraceZero F E :=
  (p.1, scaleLine p.1 p.2)

/-- The second change followed by the first, in original additive coordinates. -/
def substPair (p : Eˣ × TraceZero F E) : E × TraceZero F E :=
  scalePair (substUnit p.1 p.2, p.2)

/-- The two Jacobians of AGIKMS p. 61, relative to `dˣx dy`. -/
def JacobianStatement (F : Type u) (E : Type v)
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
    [FiniteDimensional F E] [IsModuleTopology F E]
    [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E] : Prop :=
  letI := borel Eˣ
  ∀ (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E)),
    let q := LocalField.residueNormalizedAbsoluteValue E
    let ν := (TateRecovery.multiplicativeMeasure dx).prod dy.measure
    let r := Real.sqrt (q 2)
    Measurable (scalePair (F := F) (E := E)) ∧ Measurable (substPair (F := F) (E := E)) ∧
    (ν.withDensity (fun p => ENNReal.ofReal (r⁻¹ * q p.1 ^ 2))).map scalePair =
      dx.measure.prod dy.measure ∧
    (ν.withDensity (fun p => ENNReal.ofReal
      (r ^ 3 * (q (p.1 * shiftUnit p.2 : Eˣ) ^ 2)⁻¹))).map substPair =
      dx.measure.prod dy.measure

end Langlands.Endoscopy.SU21

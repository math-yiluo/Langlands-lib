import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.LocalField.Definitions

/-! # Nilpotent orbital distributions for split groups of types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory HarmonicAnalysis

/-- Every nilpotent element of the split symplectic or odd special orthogonal
Lie algebra has a convergent quotient orbital integral defining a distribution. -/
def SplitNilConvergenceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := t2Space_of_finiteDimensional F F
    ∀ (b : Family) (n : ℕ),
    let G := points b n F
    let Y := lieSpace b n F
    letI := adjointAction b n F
    ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
      [dg.IsMulRightInvariant] (x : Y), IsNilpotent x.val →
      ∃ D : Distribution Y, Generic.QuotientOrbital dg x D

end Langlands.Endoscopy.SplitBC

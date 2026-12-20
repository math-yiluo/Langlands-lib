import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement
import Langlands.HarmonicAnalysis.Distribution.Basic
import Langlands.LocalField.Definitions

/-! # Principal orbital distributions for split symplectic and odd orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MulAction QuotientIntegration ActionOrbital HarmonicAnalysis

/-- For nonzero simple coefficients, integration over the principal nilpotent
orbit is absolutely convergent on Schwartz–Bruhat tests and defines a distribution. -/
def SplitOrbitConvergenceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (b : Family) (n : ℕ) (c : Fin n → F), (∀ i, c i ≠ 0) →
    let G := points b n F
    letI := adjointAction b n F
    ∀ (Y : lieSpace b n F), Y.val = ∑ i : Fin n, c i • negativeSimple b F i →
    let H := stabilizer G Y
    ∀ [MeasurableSpace (lieSpace b n F)] [BorelSpace (lieSpace b n F)]
      [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
      (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν →
      (∀ f : SchwartzBruhat (lieSpace b n F), Integrable (orbitFunction G Y f) ν) ∧
      ∃ D : Distribution (lieSpace b n F), ∀ f : SchwartzBruhat (lieSpace b n F),
        D f = orbitalIntegral G Y ν f

end Langlands.Endoscopy.SplitBC

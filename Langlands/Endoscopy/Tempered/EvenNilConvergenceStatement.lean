import Langlands.Endoscopy.Generic.EvenOrbit
import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.LocalField.Definitions

/-! # Even orthogonal nilpotent orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal
open Generic MeasureTheory MulAction QuotientIntegration HarmonicAnalysis ActionOrbital

/-- Every even orthogonal nilpotent orbit admits a quotient orbital distribution,
with convergence for every compatible quotient measure. -/
def EvenNilConvergenceStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p} (T : K.TopologicalData),
    let F := K.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    letI := t2Space_of_finiteDimensional F F
    ∀ (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    let Y := lieSpace m d
    letI := evenAdjoint m d
    ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
      (x : Y), IsNilpotent x.val →
      (∃ D : Distribution Y, QuotientOrbital dg x D) ∧
      let H := stabilizer G x
      ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
        [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
        (dh : Measure H) [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
        (ν : Measure (LeftQuotient H)),
        IsCompatible H dg dh ν →
        (∀ f : SchwartzBruhat Y, Integrable (orbitFunction G x f) ν) ∧
        ∃ D : Distribution Y, ∀ f : SchwartzBruhat Y, D f = orbitalIntegral G x ν f

end Langlands.Endoscopy.EvenOrthogonal

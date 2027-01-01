import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasure
import Langlands.Endoscopy.GenericIntertwining.SameLevi
import Langlands.Endoscopy.Classical.TitsEvenFullTopology

/-! # The same-Levi Arthur measure at a full even orthogonal flag -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MeasureTheory GenericIntertwining ClassicalTits.Even LocalFactor.PadicAbelian
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull
universe u

set_option maxHeartbeats 2400000 in
/-- A left correction in the full Levi gives a special representative at
the stable flag. The matrix inclusion preserves Arthur's measure on the
original same-Levi quotients, including the binary root factors. -/
def ArthurEvenMeasureStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (m : ℕ) (d : F.Carrierˣ) {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (s : EvenOrthogonal.StandardFlag m d),
    let D := fullParabolic hf F s
    let E := standardParabolic F (stableFlag s)
    let j := Subgroup.inclusion (points_le_fullPoints F m d)
    ∀ (w : Lift D D), (w.rep ∈ special m d ∨ s.wing = none ∨ s.cuts.last = m) →
      ∃ (b : D.M) (v : Lift E E), j v.rep = b.val * w.rep ∧
        ∃ e : WeylQuotient E.N v.pullback.N 1 ≃ₜ WeylQuotient D.N w.pullback.N 1,
          (∀ y : v.pullback.N, ∃ x : w.pullback.N, x.val = j y.val ∧
            e (Quotient.mk _ y) = Quotient.mk _ x) ∧
          letI := borel (WeylQuotient E.N v.pullback.N 1)
          letI := borel (WeylQuotient D.N w.pullback.N 1)
          MeasurePreserving e (evenOrthogonalArthurMeasure F m d μF E.toLevi v.pullback)
            (fullOrthogonalArthurMeasure F m d μF D.toLevi w.pullback)

end Langlands.Endoscopy.CoTempered

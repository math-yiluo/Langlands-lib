import Langlands.Endoscopy.GenericIntertwining.RootFactorProduct
import Langlands.Endoscopy.Classical.TitsEvenFull

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even (fullParabolic FullParabolicStatement)
open scoped Langlands.PadicField.CanonicalLocalField

universe u

/-- Over a split p-adic even orthogonal space, there are only finitely many
conjugates of standard full orthogonal Levis containing a given standard Levi. -/
def SplitOrthogonalLevisStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (m : ℕ) (d : F.Carrierˣ), IsSquare d.val →
  ∀ s : EvenOrthogonal.StandardFlag m d,
    (levisContaining (fun t => fullParabolic hf F t) (fullParabolic hf F s).M).Finite

end Langlands.Endoscopy.GenericIntertwining

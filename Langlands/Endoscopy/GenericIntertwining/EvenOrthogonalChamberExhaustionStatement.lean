import Langlands.Global.EvenOrthogonalChamberLocalization
import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Exhaustion of the parabolics of a block Levi in even special orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Global.EvenOrthogonalGroupScheme
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u

/-- For the Levi with a residual even special orthogonal group other than split
`SO₂`, every parabolic with that Levi is given by a self-dual ordering of the
blocks of the widened cuts, and every such ordering occurs. -/
def EvenOrthogonalChamberExhaustionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (c : EvenOrthogonal.Cuts m), (c.last = m → ¬ IsSquare d.val) →
    let std := fun s : EvenOrthogonal.StandardFlag m d =>
      EvenOrthogonal.MatrixModel.standardParabolic F s
    parabolicsWithLevi std (std ⟨c, none⟩).M = localChamberParabolics F d c

end Langlands.Endoscopy.GenericIntertwining

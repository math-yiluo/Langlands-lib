import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # The chamber geometry of the parabolic subgroups of the full even orthogonal group

For the full isometry group `O_{2m+2}` of the quadratic form of discriminant `d` over a
p-adic field, with its standard parabolic subgroups `fullParabolic hf F s` indexed by
standard flags, the root-hyperplane count `chamberDistance` is a chamber distance on `P(M)`
for every Levi subgroup `M`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even (fullParabolic FullParabolicStatement)
open scoped Langlands.PadicField.CanonicalLocalField

universe u

/-- `ChamberGeometry` holds for the standard parabolic subgroups `fullParabolic hf F s` of
`ClassicalTits.Even.fullPoints m d` (the full orthogonal group `O_{2m+2}`), indexed by the
standard flags `s`. -/
def FullOrthogonalChamberStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ),
    ChamberGeometry (fun s : EvenOrthogonal.StandardFlag m d => fullParabolic hf F s)

end Langlands.Endoscopy.GenericIntertwining

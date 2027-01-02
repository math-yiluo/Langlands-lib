import Langlands.Endoscopy.GenericIntertwining.LeviChambers
import Langlands.Endoscopy.Classical.TitsEvenFull

/-! # Chamber geometry for extended Levi subgroups of the full even orthogonal group

For the full isometry group `O_{2m+2}` of the quadratic form of discriminant `d` over a
p-adic field, with its standard parabolic subgroups `fullParabolic hf F s` indexed by
standard flags, the root-hyperplane count `chamberDistance` is a chamber distance on `P(M)`
for Levi subgroups `M` conjugate to the Levi of an extended flag.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits.Even (fullParabolic FullParabolicStatement)
open Aubert.General
open scoped Langlands.PadicField.CanonicalLocalField

universe u

/-- For a base flag whose Levi extends by the reflection, the root count
gives a chamber distance. Both the set of parabolics and the count use the
whole standard family of `O_{2m+2}`. -/
def FullOrthogonalExtendedLeviChamberStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ)
    (d : F.Carrierˣ),
    let std := fun s : EvenOrthogonal.StandardFlag m d => fullParabolic hf F s
    ∀ (s : EvenOrthogonal.StandardFlag m d) (g : ClassicalTits.Even.fullPoints m d),
      s.wing = none ∨ s.cuts.last = m →
      let M := conjugateSubgroup g (std s).M
      ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M)

end Langlands.Endoscopy.GenericIntertwining

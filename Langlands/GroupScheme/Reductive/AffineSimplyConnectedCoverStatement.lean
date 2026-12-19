import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Statement: the simply connected central cover of a semisimple group scheme over an affine base -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- **Existence of the simply connected central cover over an affine base** (Conrad 2014,
Exercise 6.5.2(i), existence part, for `S = Spec A`). Let `G` be a semisimple group scheme
over `Spec A`: a reductive group scheme whose geometric fibres are semisimple. Then there is a
central isogeny `π : C ⟶ G` from a reductive group scheme `C` over `Spec A` whose geometric
fibres are simply connected. -/
def AffineSimplyConnectedCentralCoverStatement : Prop :=
  ∀ (A : Type u) [CommRing A] (G : GroupScheme (Spec (CommRingCat.of A))), IsReductive G →
    (∀ s : Spec (CommRingCat.of A), IsSemisimple (geometricFiber G s)) →
      ∃ (C : GroupScheme (Spec (CommRingCat.of A))) (π : C ⟶ G),
        IsReductive C ∧ IsFibrewiseSimplyConnected C ∧ IsCentralIsogeny π

end Langlands.GroupScheme

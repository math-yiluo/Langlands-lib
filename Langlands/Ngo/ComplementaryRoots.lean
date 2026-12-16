import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Complementary roots for an endoscopic subsystem -/

namespace Langlands.Ngo

variable {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Inclusion of root and coroot pairs on the same paired lattices. -/
def IsRootSubdatum (G : RootDatum I X Y) (H : RootDatum J X Y) : Prop :=
  G.toLinearMap = H.toLinearMap ∧
  ∀ j, ∃ i, G.root i = H.root j ∧ G.coroot i = H.coroot j

/-- A choice of one representative of each opposite pair outside the subsystem. -/
def IsComplementaryHalf (G : RootDatum I X Y) (H : RootDatum J X Y) (S : Finset X) : Prop :=
  (∀ x, x ∈ Set.range G.root \ Set.range H.root ↔ x ∈ S ∨ -x ∈ S) ∧
  ∀ x ∈ S, -x ∉ S

/-- The complementary product is invariant under the smaller Weyl group. Its sign
may depend on the representatives, and its square controls the full products. -/
def ComplementaryRootsStatement : Prop :=
  ∀ (I J X Y : Type*) [AddCommGroup X] [AddCommGroup Y] [Fintype I] [Fintype J]
    (G : RootDatum I X Y) (H : RootDatum J X Y) [G.IsReduced], IsRootSubdatum G H →
    (∀ w : H.weylGroup, ∃ v : G.weylGroup, ∀ x : X, w • x = v • x) ∧
    (∃ S, IsComplementaryHalf G H S) ∧
    ∀ (S : Finset X), IsComplementaryHalf G H S →
      ∀ (A : Type*) [CommRing A] (f : X →+ A),
        (∀ w : H.weylGroup, (∏ x ∈ S, f (w • x)) = ∏ x ∈ S, f x) ∧
        (∀ T, IsComplementaryHalf G H T →
          (∏ x ∈ T, f x) = (∏ x ∈ S, f x) ∨ (∏ x ∈ T, f x) = -(∏ x ∈ S, f x)) ∧
        (∏ i, f (G.root i)) = (∏ j, f (H.root j)) * (-1) ^ S.card * (∏ x ∈ S, f x) ^ 2

end Langlands.Ngo

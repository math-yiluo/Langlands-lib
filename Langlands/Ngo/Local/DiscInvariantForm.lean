import Langlands.GroupScheme.Lie.InvariantSecondForm

/-! # Perfect invariant forms for the adjoint representation in good characteristic -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.Lie.InvariantSecondForm
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo.Local

/-- In good characteristic different from two, one invariant function
gives a perfect second form at the origin, preserved by the adjoint action
on all affine tests and invariant under the bracket over the ground field. -/
def DiscInvariantFormStatement : Prop :=
  ∀ {k : Type u} [Field k] [NeZero (2 : k)]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (p : SplitPinning G), GoodCharacteristic k p.base →
    ∃ Φ ∈ adjointInvariants G,
      (form G Φ k).IsSymm ∧ (form G Φ k).Nondegenerate ∧
      (∀ (A : Type u) [CommRing A] [Algebra k A] (g : AffinePoints G A)
        (x y : Additive (lieKernel G A)),
        form G Φ A (adjoint G A g x) (adjoint G A g y) = form G Φ A x y) ∧
      ∀ z x y : Additive (lieKernel G k),
        form G Φ k ⁅z, x⁆ y + form G Φ k x ⁅z, y⁆ = 0

end Langlands.Ngo.Local

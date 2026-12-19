import Langlands.GroupScheme.Absolute.Borel

/-! # Statement: a finite-order automorphism of a connected solvable group stabilizes a maximal
torus -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **A finite-order automorphism of a connected solvable group stabilizes a maximal torus.**
Let `H` be a smooth, affine, connected and solvable group scheme over an algebraically closed
field `K` of characteristic zero, and `α` an automorphism of `H` with `α ^ m = 1` for some
`m > 0`. Then `H` has a maximal torus `j : T ⟶ H` that `α` maps into itself: there is an
endomorphism `β` of `T` with `β ≫ j = j ≫ α`.

This is R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer. Math. Soc. 80
(1968), 7.6, for automorphisms of finite order in characteristic zero, which are semisimple. -/
def SolvableFiniteOrderStableMaximalTorusStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left], IsSolvableGroupScheme H →
    ∀ (α : Aut H) (m : ℕ), 0 < m → α ^ m = 1 →
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (j : T.toGrp ⟶ H) (β : T ⟶ T),
        IsMaximalTorus j ∧ CommGroupScheme.groupHom β ≫ j = j ≫ α.asIso.hom

end Langlands.GroupScheme

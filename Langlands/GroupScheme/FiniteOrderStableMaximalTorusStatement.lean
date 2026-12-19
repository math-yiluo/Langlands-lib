import Langlands.GroupScheme.Torus.Maximal

/-! # A maximal torus stable under a finite-order automorphism -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **A finite-order automorphism stabilizes a maximal torus.** Let `H` be a smooth, affine,
connected group scheme over an algebraically closed field `K` of characteristic zero, and `α`
an automorphism of `H` of finite order `m > 0`. Then `H` has a maximal torus `j : T ⟶ H` that
`α` maps into itself: there is an endomorphism `β` of `T` with `β ≫ j = j ≫ α`.

This is the maximal-torus part of R. Steinberg, *Endomorphisms of linear algebraic groups*,
Mem. Amer. Math. Soc. 80 (1968), Theorem 7.5: a semisimple automorphism of a connected linear
algebraic group over an algebraically closed field fixes a Borel subgroup `B` and a maximal
torus of `B`. In characteristic zero an automorphism of finite order is semisimple. -/
def FiniteOrderStableMaximalTorusStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (H : GroupScheme (Spec (CommRingCat.of K))) [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] (α : Aut H) (m : ℕ), 0 < m → α ^ m = 1 →
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (j : T.toGrp ⟶ H) (β : T ⟶ T),
        IsMaximalTorus j ∧ CommGroupScheme.groupHom β ≫ j = j ≫ α.asIso.hom

end Langlands.GroupScheme

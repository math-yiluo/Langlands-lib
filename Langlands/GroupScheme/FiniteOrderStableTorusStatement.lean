import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Rational.Characters

/-! # A torus through a fixed semisimple point, stable under a finite-order automorphism -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **A stable torus through a fixed semisimple point.** Let `G` be a connected reductive
group over an algebraically closed field `K` of characteristic zero, `α` an automorphism of
`G` of finite order `m > 0`, and `s ∈ G(K)` a point fixed by `α` that lies in the image of a
torus. Then `s` lies in a closed subtorus `A ⊆ G` that `α` maps into itself: there is an
endomorphism `β` of `A` with `β ≫ i = i ≫ α` for the inclusion `i : A ⟶ G`.

This is derived from R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer.
Math. Soc. 80 (1968), Theorem 7.5 (a semisimple automorphism fixes a Borel subgroup and a
maximal torus of it), applied to the restriction of `α` to the identity component of the
centralizer of `s`; the point `s` is central there and so lies in every maximal torus. -/
def FiniteOrderStableTorusStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (G : GroupScheme (Spec (CommRingCat.of K))), IsConnectedReductive G →
    ∀ (α : Aut G) (m : ℕ), 0 < m → α ^ m = 1 →
    ∀ s : rationalPoints G, s ≫ α.asIso.hom.hom.hom = s →
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G),
          IsTorus T.toGrp ∧ s ∈ (rationalPoints.map i).range) →
      ∃ (A : CommGroupScheme (Spec (CommRingCat.of K))) (i : A.toGrp ⟶ G) (β : A ⟶ A),
        IsTorus A.toGrp ∧ IsClosedSubgroup i ∧
          CommGroupScheme.groupHom β ≫ i = i ≫ α.asIso.hom ∧
          s ∈ (rationalPoints.map i).range

end Langlands.GroupScheme

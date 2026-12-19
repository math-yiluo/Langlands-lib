import Langlands.GroupScheme.SchemeActionRationalPoints
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Orbit maps of smooth affine groups in characteristic zero

Let `G` be a smooth affine group scheme over a field `k` of characteristic zero acting on an
affine scheme `X` of finite type over `k`, and let `x ∈ X(k)`. The orbit map
`G → X, g ↦ g · x` factors as a smooth morphism followed by an immersion: it factors through
the quotient `G / G_x` by the stabilizer of `x`, the quotient map `G → G / G_x` is smooth
because `G_x` is smooth by Cartier's theorem, and `G / G_x → X` is an immersion
(Milne, *Algebraic Groups*, 2017: Proposition 7.17, p. 143, for the immersion;
Proposition 7.15, p. 142, for smoothness of `G → G / H` when `H` is smooth; Cartier's
Theorem 3.23, p. 71, for smoothness of `G_x`). -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- Over a field of characteristic zero, the orbit map of a rational point under an action
of a smooth affine group scheme on an affine scheme of finite type is a smooth morphism
followed by an immersion. -/
def SmoothOrbitImmersionStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth G.X.hom] [IsAffineHom G.X.hom] (X : Over (Spec (CommRingCat.of k)))
    [IsAffineHom X.hom] [LocallyOfFiniteType X.hom] (a : SchemeAction G X)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X),
    ∃ (Q : Over (Spec (CommRingCat.of k))) (q : G.X ⟶ Q) (j : Q ⟶ X),
      Smooth q.left ∧ IsImmersion j.left ∧ q ≫ j = a.orbitMap x

end Langlands.GroupScheme

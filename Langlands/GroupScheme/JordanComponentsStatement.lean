import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Rational.Characters

/-! # Jordan components of a rational point in characteristic zero -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Jordan components of a rational point.** Let `G` be a connected reductive group over an
algebraically closed field `K` of characteristic zero and `g ∈ G(K)`. Then `g = s * u` with
commuting `s, u ∈ G(K)` such that:

* `s` lies in the image of a homomorphism from a torus into `G`;
* for every smooth closed subgroup `j : H ⟶ G` whose `K`-points contain `g`, the point `s`
  lies in `H(K)` and the point `u` lies in the identity component `H⁰(K)`.

This is the multiplicative Jordan decomposition `g = g_s g_u` of Milne, *Algebraic Groups*
(2017), Theorem 9.18, together with three classical complements: homomorphisms preserve
Jordan decompositions (Milne 9.21), so `g_s` and `g_u` lie in every closed subgroup containing
`g`; a semisimple element of a connected group variety over an algebraically closed field lies
in a maximal torus (Milne, Corollary 17.36); and in characteristic zero a unipotent element `u`
of an algebraic group `H` is `φ(1)` for a homomorphism `φ : 𝔾_a ⟶ H` (Milne 14.30), so it lies
in the identity component of `H`. -/
def JordanComponentsStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (hG : IsConnectedReductive G)
    (g : rationalPoints G),
    ∃ s u : rationalPoints G, s * u = g ∧ s * u = u * s ∧
      (∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G),
        IsTorus T.toGrp ∧ s ∈ (rationalPoints.map i).range) ∧
      ∀ (H : GroupScheme (Spec (CommRingCat.of K))) (j : H ⟶ G)
        (hj : IsClosedSubgroup j) (hH : Smooth H.X.hom),
        letI : Smooth H.X.hom := hH
        letI : IsAffineHom G.X.hom := hG.isAffineHom
        letI : IsClosedImmersion j.hom.hom.left := hj
        letI : IsAffineHom H.X.hom := by
          have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
          simpa only [Over.w] using h
        g ∈ (rationalPoints.map j).range →
          s ∈ (rationalPoints.map j).range ∧
            u ∈ (rationalPoints.map (identityComponentι H ≫ j)).range

end Langlands.GroupScheme

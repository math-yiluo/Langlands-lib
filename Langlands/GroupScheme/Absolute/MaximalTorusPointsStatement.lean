import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Torus.Maximal
import Mathlib.GroupTheory.Nilpotent

/-! # Maximal tori of a smooth affine group on rational points

Statements about the group `G(k)` of rational points of a smooth affine group scheme `G` over
a field `k`, its identity component and its maximal tori, used in the proof of the theorem of
Borel–Serre (Serre, *Galois cohomology*, III.4.3, proof of Theorem 4). Here `G(k)` is the group
`Over.mk (𝟙 (Spec k)) ⟶ G.X`, the points of `G⁰` are the image of `identityComponentι G`, and
the points of a torus `j : S ⟶ G` are the image of `j` on rational points. -/

namespace Langlands.GroupScheme

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj

universe u

/-- **Conjugacy of maximal tori on rational points** (Milne, *Algebraic Groups* (2017),
Theorem 17.10, applied to the identity component). For a smooth affine group scheme `G` over
an algebraically closed field `k` and maximal tori `j : S ⟶ G` and `j' : S' ⟶ G`, the rational
points `T` of `j` lie in the rational points `G⁰(k)` of the identity component, and the rational
points `T'` of `j'` are `g⁻¹ T g` for some `g ∈ G⁰(k)`. -/
def MaximalTorusPointsConjugacyStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (S S' : CommGroupScheme (Spec (CommRingCat.of k))) (j : S.toGrp ⟶ G) (j' : S'.toGrp ⟶ G),
    IsMaximalTorus j → IsMaximalTorus j' →
      (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ≤
          (SubgroupFunctor.range (identityComponentι G)).carrier
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ∧
        ∃ g ∈ (SubgroupFunctor.range (identityComponentι G)).carrier
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
          ∀ x, x ∈ (SubgroupFunctor.range j').carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ↔
            g * x * g⁻¹ ∈ (SubgroupFunctor.range j).carrier
              (Over.mk (𝟙 (Spec (CommRingCat.of k))))

/-- **The Cartan subgroup on rational points** (Milne, *Algebraic Groups* (2017),
Corollary 17.39(c), Proposition 17.44, Corollary 16.48 and Lemma 15.2; Serre, *Galois
cohomology*, III.4.3, proof of Theorem 4 (ii)). Let `G` be a smooth affine group
scheme over an algebraically closed field `k` of characteristic `0`, `j : S ⟶ G` a maximal torus
with rational points `T` and `G⁰(k)` the rational points of the identity component. There is a
subgroup `U` of `G⁰(k)` (the rational points of the unipotent part of the Cartan subgroup
`C_{G⁰}(S) = S × U`) commuting with `T`, such that every element of `G⁰(k)` commuting with `T` is
a product `t v` with `t ∈ T` and `v ∈ U`, `T ∩ U = 1`, `U` is nilpotent and `v ↦ vⁿ` is a
bijection of `U` for every `n ≠ 0`. -/
def CartanPointsDecompositionStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (j : S.toGrp ⟶ G), IsMaximalTorus j →
      ∃ U : Subgroup (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X),
        (∀ v ∈ U, v ∈ (SubgroupFunctor.range (identityComponentι G)).carrier
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ∧
          ∀ t ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
            t * v = v * t) ∧
        (∀ x ∈ (SubgroupFunctor.range (identityComponentι G)).carrier
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
          (∀ t ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
            t * x = x * t) →
          ∃ t ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
            ∃ v ∈ U, x = t * v) ∧
        (∀ x ∈ (SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))),
          x ∈ U → x = 1) ∧
        Group.IsNilpotent U ∧
        (∀ n : ℕ, n ≠ 0 → Function.Bijective fun v : U => v ^ n)

/-- **Finiteness of the Weyl group on rational points.** For a smooth affine group scheme `G`
over an algebraically closed field `k` and a maximal torus `j : S ⟶ G` with rational points `T`,
the centralizer of `T` in `G(k)` has finite index in the normalizer of `T` in `G(k)`. In the
source, the quotient of the normalizer of `S` by its centralizer is an étale group scheme of
finite presentation, hence finite over `k` (Conrad, *Reductive group schemes* (2014),
Theorem 2.3.1, Proposition 2.1.2 and Lemma 2.2.4),
and since `T` is dense in `S` its normalizer and centralizer in `G(k)` are the rational points
of the normalizer and centralizer of `S`. -/
def TorusWeylPointsFiniteStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (j : S.toGrp ⟶ G), IsMaximalTorus j →
      Finite (Subgroup.normalizer
          ((SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :
            Set (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X)) ⧸
        (Subgroup.centralizer
          ((SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :
            Set (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X))).subgroupOf
          (Subgroup.normalizer
            ((SubgroupFunctor.range j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) :
              Set (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X))))

/-- **Rational points of a torus over an algebraically closed field.** For a torus `S` over an
algebraically closed field `k`, `S(k) ≅ (kˣ)ʳ`: every rational point is an `n`-th power and only
finitely many rational points have `sⁿ = 1`, for every `n ≠ 0`. -/
def TorusRationalPointsDivisibleStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (S : CommGroupScheme (Spec (CommRingCat.of k))),
    IsTorus S.toGrp → ∀ n : ℕ, n ≠ 0 →
      Function.Surjective
          (fun s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.toGrp.X => s ^ n) ∧
        {s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ S.toGrp.X | s ^ n = 1}.Finite

end Langlands.GroupScheme

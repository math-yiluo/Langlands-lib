import Langlands.GroupScheme.SimplyConnected.DerivedCover
import Langlands.GroupScheme.Reductive.AlmostSimple

/-!
# The lift condition on homomorphisms of reductive groups (KP p.492)

Let `f : G ⟶ H` be a homomorphism of connected reductive groups over a field `k`. It factors as
a quotient map `q : G ⟶ f(G)` followed by a closed immersion `j : f(G) ⟶ H`, and `q` lifts to a
unique homomorphism `f' : G_sc ⟶ f(G)_sc` of simply connected covers of the derived groups.
Kaletha–Prasad impose on `f` the condition that the restriction of `f'` to each `k`-simple
factor of `G_sc` is either trivial or an isomorphism onto its image.

* `GroupScheme.IsQuotientHom q`: `q` is faithfully flat (flat and surjective).
* `GroupScheme.IsLiftOfImage f q j dG πG dI πI f'`: the data `(q, j, dG, πG, dI, πI, f')` are an
  image factorization of `f`, simply connected covers of the derived groups of `G` and of the
  image, and the lift `f'` of `q`.
* `GroupScheme.SatisfiesLiftCondition f`: the lift condition of KP p.492.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- `q : G ⟶ I` is a quotient map: the underlying morphism of schemes is faithfully flat, that
is, flat and surjective (KP §14.1). -/
def IsQuotientHom {G I : GroupScheme (Spec (CommRingCat.of k))} (q : G ⟶ I) : Prop :=
  Flat q.hom.hom.left ∧ Function.Surjective q.hom.hom.left

/-- The data of the lift condition for `f : G ⟶ H` (KP p.492):

* `q : G ⟶ I` is a quotient map and `j : I ⟶ H` a closed immersion with `q ≫ j = f`, so that
  `I` is the image `f(G)`;
* `πG : G_sc ⟶ G_der` and `dG : G_der ⟶ G` exhibit `G_sc` as the simply connected cover of the
  derived group of `G`, and `πI`, `dI` do the same for `I`;
* `f' : G_sc ⟶ I_sc` lifts `q`: `f' ≫ πI ≫ dI = πG ≫ dG ≫ q`. -/
structure IsLiftOfImage {G H I Gder Gsc Ider Isc : GroupScheme (Spec (CommRingCat.of k))}
    (f : G ⟶ H) (q : G ⟶ I) (j : I ⟶ H) (dG : Gder ⟶ G) (πG : Gsc ⟶ Gder) (dI : Ider ⟶ I)
    (πI : Isc ⟶ Ider) (f' : Gsc ⟶ Isc) : Prop where
  /-- `f = j ∘ q`. -/
  comp_eq : q ≫ j = f
  /-- `q` is a quotient map. -/
  isQuotientHom : IsQuotientHom q
  /-- `j` is a closed immersion. -/
  isClosedSubgroup : IsClosedSubgroup j
  /-- `G_sc → G_der → G` is the simply connected cover of the derived group of `G`. -/
  cover_source : IsSimplyConnectedDerivedCover dG πG
  /-- `I_sc → I_der → I` is the simply connected cover of the derived group of `I`. -/
  cover_image : IsSimplyConnectedDerivedCover dI πI
  /-- `f'` lifts `q`. -/
  lift_comp : f' ≫ πI ≫ dI = πG ≫ dG ≫ q

/-- The lift condition of KP p.492 on `f : G ⟶ H`: for an image factorization `f = j ∘ q`,
simply connected covers of the derived groups of `G` and of `f(G)` and the lift
`f' : G_sc ⟶ f(G)_sc` of `q`, the restriction of `f'` to every `k`-simple factor `G'` of `G_sc`
(an almost simple closed normal subgroup `e : G' ⟶ G_sc`) is either trivial or a monomorphism,
that is, an isomorphism onto its image. -/
def SatisfiesLiftCondition {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H) : Prop :=
  ∃ (I Gder Gsc Ider Isc : GroupScheme (Spec (CommRingCat.of k))) (q : G ⟶ I) (j : I ⟶ H)
    (dG : Gder ⟶ G) (πG : Gsc ⟶ Gder) (dI : Ider ⟶ I) (πI : Isc ⟶ Ider) (f' : Gsc ⟶ Isc),
    IsLiftOfImage f q j dG πG dI πI f' ∧
      ∀ (G' : GroupScheme (Spec (CommRingCat.of k))) (e : G' ⟶ Gsc),
        IsClosedSubgroup e → (SubgroupFunctor.range e).IsNormal → IsAlmostSimple G' →
          SubgroupFunctor.range (e ≫ f') = ⊥ ∨ Mono (e ≫ f').hom.hom.left

end Langlands.GroupScheme

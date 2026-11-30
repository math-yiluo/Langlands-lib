# Naturality of the inertia-invariant Tate equivalence for homomorphisms

The module `Langlands.AbelianScheme.NeronInertiaTateHomNaturality` proves that the
specialization isomorphism `NeronModel.inertiaInvariantTateEquiv` (SGA 7 I, Exposé IX, 2.2.5)
commutes with homomorphisms of abelian varieties that extend to their Néron models. It states
this as the proposition `Langlands.AbelianScheme.NeronInertiaTateHomNaturalityStatement` and
proves it as the theorem `Langlands.AbelianScheme.neronInertiaTateHomNaturality`, from the
lemma `NeronModel.inertiaInvariantTateEquiv_naturality`.

## Setting

`W` is a discrete valuation ring with fraction field `L`, residue field `k` and `k̄` the
algebraic closure of `k`. `f : A ⟶ A'` is a homomorphism of abelian schemes over `Spec L`, and
`N`, `N'` are Néron models of `A`, `A'` over `W`. `F : N.group ⟶ N'.group` is a homomorphism of
commutative group schemes over `Spec W` whose generic fibre is `f`, in the sense of the
hypothesis

`hF : AbelianScheme.commHom f ≫ N'.genericIso.hom =
  N.genericIso.hom ≫ (CommGroupScheme.baseChange (specGenericFibreInclusion W L)).map F`.

`ℓ` is a prime, `s : Spec Ω ⟶ Spec L` is a geometric point with `Ω` algebraically closed, and
`hu` says that the powers of `ℓ` are invertible on `Spec L`. For the main theorem `W` is moreover
strictly Henselian (`HenselianLocalRing W` and `IsSepClosed (ResidueField W)`) and `ℓ` is
invertible in `W` (`hℓ`). `i : J ⟶ N.geometricSpecialFibre` and
`i' : J' ⟶ N'.geometricSpecialFibre` are relative identity components
(`GroupScheme.IsRelativeIdentityComponent`) of the geometric special fibres, and `φ : J ⟶ J'`
is a homomorphism compatible with the geometric special fibre of `F`:

`hφ : φ ≫ i' = i ≫ (CommGroupScheme.baseChange (geometricSpecialPoint W)).map F`.

## The statement

`NeronInertiaTateHomNaturalityStatement` quantifies over all the data above (in universe `u`),
and over an inertia-fixed vector `v` of the rational Tate module of `A` and an inertia-fixed
vector `v'` of that of `A'` (elements of `Tate.PrimeAdic.rationalFixed s (geometricFiberFinite
s) torsionFiniteEtale _ ℓ hu`, the vectors fixed by the whole étale fundamental group of
`Spec L` at `s`, which over the strictly Henselian `W` is the inertia group) with `v' = V_ℓ(f) v` in the rational Tate module of `A'` at `s`.
Its conclusion is

`GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom φ)
    (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v) =
  N'.inertiaInvariantTateEquiv s ℓ hℓ hu i' hi' v'`,

so the square formed by `V_ℓ(f)` on inertia-fixed vectors, the two specialization isomorphisms
and `V_ℓ(φ) : V_ℓ(J) → V_ℓ(J')` commutes. The statement does not assert that `F` or `φ` exists.
Given `f`, the Néron mapping property extends it to the Néron models, and a homomorphism of
smooth group schemes over `k̄` maps one identity component into the other; these existence
results are not part of this module.

## Contents

In the namespace `Langlands.GroupScheme.Tate.PrimeAdic`, for commutative group objects over
arbitrary schemes:

- `pointMap_comp` and `rationalPointMap_comp`: the integral and rational Tate maps of a
  composite of homomorphisms of point groups are the composites of the Tate maps. The
  integral formula is checked at each torsion level through `toSection_injective`; the
  rational formula follows from it by scalar extension, using `LinearMap.baseChange_comp`.
- `pointMap_postcompPoints` and `rationalPointMap_postcompPoints`: for a homomorphism
  `f : G ⟶ H` of commutative group objects, the Tate map of `GroupScheme.postcompPoints T f`
  is the Tate map `map T p f` of `f`, and likewise for the rational versions `rationalMap`.

In the namespace `Langlands.AbelianScheme.NeronModel`:

- `specialPointsHom_naturality`: reduction of integral points to the geometric special fibre,
  `NeronModel.specialPointsHom`, commutes with postcomposition by `F` and by its geometric
  special fibre. The proof transports along `baseChangePointsEquiv` and uses
  `baseChangePointsEquiv_comp`.
- `genericPointsHom_naturality`: restriction of integral points to the generic fibre,
  `NeronModel.genericPointsHom`, commutes with postcomposition by `F` and by `f`. The
  hypothesis `hF` is rewritten into the form `N.genericIso.inv ≫ commHom f = (base change of
  F) ≫ N'.genericIso.inv`, and the rest is again `baseChangePointsEquiv_comp`.
- `geometricPointsHom_naturality`: the same for `NeronModel.geometricPointsHom`, which is
  `genericPointsHom` followed by restriction along `s` (`Tate.pointRestriction_apply`).
- `rationalPointMap_geometricPointsHom_fixedTateEquiv`: for a vector `v` of `V_ℓ(A)` fixed
  by the whole étale fundamental group of `Spec L` at `s` (the subspace
  `Tate.PrimeAdic.rationalFixed`), the rational Tate map of `geometricPointsHom` sends
  `fixedTateEquiv v` back to `v`. Here `fixedTateEquiv` is an instance of
  `Tate.PrimeAdic.rationalFixedEquiv`, whose inverse is the rational Tate map of
  `geometricPointsHom` with codomain restricted to the fixed subspace. Writing `v` as the
  image of `fixedTateEquiv v` under this inverse and taking the underlying vector of the
  rational Tate module of `A` gives the lemma.
- `fixedTateEquiv_naturality`: for vectors `v` and `v'` fixed by the whole étale fundamental
  group of `Spec L` at `s`, if `v' = V_ℓ(f) v`, then `fixedTateEquiv v'` is the image of
  `fixedTateEquiv v` under the rational Tate map of postcomposition with `F`. Both vectors
  have the same image under the rational Tate map of `N'.geometricPointsHom s` (by
  `geometricPointsHom_naturality` and the composition lemmas), and `fixedTateEquiv_apply`
  identifies `fixedTateEquiv v'`.

These two lemmas hold without a Henselian hypothesis and concern the vectors fixed by the
whole étale fundamental group. Over a strictly Henselian base the inertia group is the whole
fundamental group of `Spec L`, so these are exactly the inertia-fixed vectors of the main
square below, which is stated under that hypothesis.
- `inertiaInvariantTateEquiv_naturality`: the main square. Since
  `identityComponentTateEquiv` for `i'` is injective, it suffices to compare images in the
  rational Tate module of the geometric special fibre of `N'`. By definition
  `inertiaInvariantTateEquiv` is `fixedTateEquiv`, then `specialTateEquiv`, then the inverse of
  `identityComponentTateEquiv`. The hypothesis `hφ` says that postcomposition with `φ` and
  then `i'` equals postcomposition with `i` and then the special fibre of `F`. Combining this
  with `fixedTateEquiv_naturality`, `specialPointsHom_naturality`, the formulas
  `specialTateEquiv_apply` and `identityComponentTateEquiv_apply`, and the composition lemmas
  gives the equality.

In the namespace `Langlands.AbelianScheme`, `NeronInertiaTateHomNaturalityStatement` packages
the main square as a proposition, and `neronInertiaTateHomNaturality` proves it by
`NeronModel.inertiaInvariantTateEquiv_naturality`.

## Mathematical origin

In SGA 7 I, Exposé IX, (2.2.3.2)–(2.2.3.3), Grothendieck considers the finite parts of the
`ℓ`-power torsion schemes of the relative identity component `A°` of the Néron model. They
form a projective system `T_ℓ(A°)^f`, and (2.2.3.3) identifies its special fibre functorially
with the Tate module `T_ℓ(A_o°)` of the identity component of the special fibre. Proposition
2.2.5 identifies the associated integral fixed part on the generic fibre (2.2.3.4) with the inertia
invariants `T_ℓ(A_K)^I`, for a Henselian base on which `ℓ` is invertible. The Library's
`NeronModel.inertiaInvariantTateEquiv` realizes the composite identification over a strictly
Henselian base through points of the Néron model: restriction to the generic fibre, reduction
to the special fibre, and inclusion of the identity component. Each of these maps commutes
with any homomorphism of Néron models. This module proves the induced naturality square on
rational Tate modules of points, checking it map by map.

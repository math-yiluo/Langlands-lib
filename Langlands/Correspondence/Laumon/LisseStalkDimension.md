# Stalks of a cohomology sheaf on an open where it is lisse

Module `Langlands.Correspondence.Laumon.LisseStalkDimension`, namespace
`Langlands.Henniart.Laumon`. In Laumon 1987, (2.2.1), p. 155, the local term of a constructible
complex `K` at a closed point `z` of a curve compares the geometric stalks of the cohomology
sheaves `𝓗^i K` at `z̄` with their generic geometric stalks; on an open where `𝓗^i K` is lisse the
two have the same dimension, because a lisse sheaf on a connected scheme has stalks of constant
rank. This module proves `lisseStalkDimension : LisseStalkDimensionStatement`, without further
hypotheses.

## Geometric stalks

Let `l` be a prime.

- `finrank_geometricStalkFunctor_comp`: for geometric points `a : Spec K → Y` with `K`
  algebraically closed, a morphism `g : Y → Z` and an `l`-adic sheaf `H` on `Z`, the geometric
  stalk of `H` at `a ≫ g` and the geometric stalk of `g^* H` at `a` have the same dimension. The
  isomorphism is `adicUpperStarComp` (`(a ≫ g)^* ≅ g^* ⋙ a^*`) followed by global sections.
- `exists_comp_ι_eq`: a point `Spec K → Z` whose image lies in an open `U` factors through the
  inclusion `U → Z` (`IsOpenImmersion.lift`).
- `finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf`: let `U` be an irreducible open of `Z`
  and `H` a sheaf on `Z` whose restriction to `U` is lisse. Then the geometric stalks of `H` at
  any two geometric points with image in `U` have the same dimension. Both points factor through
  `U`, and the stalks of a lisse sheaf on an irreducible scheme at all geometric points have the
  same dimension (`IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq`).

## The stalk dimension at a closed point

Let `X` be a separated scheme of finite type over a finite field `k`, `ℓ` a prime invertible in
`k`, `K` a bounded constructible complex on `X` and `i` an integer.

- `weilRealizationHomologySheafIso`: the `i`-th cohomology sheaf of the Weil realization of `K`
  is, as a pro-étale Weil sheaf, the pullback of `𝓗^i K` (`curveCohomologySheaf`) to the
  geometric fibre `X_k̄ → X` with its canonical Weil structure
  (`ProEtaleWeilSheaf.geometricFiberPullback`). The isomorphism is built after the faithful
  functor `ProEtaleWeilSheaf.toCondensed` to condensed modules on the geometric fibre and pulled
  back along it (`Functor.preimageIso`). After that functor, `𝓗^i` commutes with passing to
  condensed modules (`ProEtaleWeilSheaf.homologyFunctorCompToCondensedIso`); the Weil
  realization becomes the derived geometric-fibre pullback
  (`WeilComplex.finiteBaseNativeDescentComparison`); that exact pullback commutes with `𝓗^i`
  (`Functor.mapDerivedCategoryHomologyFunctorIso`); and the counit of
  `adicSheafEquivCondensedMod` together with `ProEtaleWeilSheaf.geometricFiberPullbackCompToCondensedIso`
  identify the result with the condensed module of the pulled-back sheaf.
- `stalkDimension_eq_finrank_geometricStalkFunctor`: for a closed point `z`, `stalkDimension`
  is the dimension of the geometric stalk of `𝓗^i K` at the composite of the geometric point
  `Spec k̄ → X_k̄` over `z` (`Scheme.Hom.geometricFiberPointOfFinitePoint`) with the projection
  `X_k̄ → X` (`Scheme.Hom.geometricFiberProj`). The stalk of a Weil sheaf at
  `z` is by definition the geometric stalk of its underlying sheaf at the geometric point of `X_k̄`
  over `z`; the previous isomorphism and `finrank_geometricStalkFunctor_comp` give the claim.

## The generic point

Let `X` be an integral scheme.

- `genericStalk_finrank_eq`: `genericStalk` is the geometric stalk at `genericGeometricPoint`
  (by definition).
- `genericGeometricPoint_base`: the generic geometric point `Spec K(X)^alg → X` has image the
  generic point of `X`: the spectrum of a field has a single point, which goes to the closed
  point of `Spec 𝒪_{X,η}` and then to `η`.

## The statement

- `lisseStalkDimension : LisseStalkDimensionStatement`. Let `U` be an open on which `𝓗^i K` is
  lisse and `z ∈ U` a closed point. Then `U` is nonempty and irreducible, being open in the
  integral scheme `X`. By `stalkDimension_eq_finrank_geometricStalkFunctor` and
  `genericStalk_finrank_eq` both sides are dimensions of geometric stalks of `𝓗^i K`, at a
  geometric point over `z` and at the generic geometric point. Both points have image in `U`: the
  first lies over `z`, and the generic point lies in every nonempty open. So
  `finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf` applies.

# The derived pullback of an extension by zero along a map missing the open

The module `Langlands.AlgebraicGeometry.ProEtaleZeroExtensionDisjointPullback` proves that the
derived pullback of a levelwise extension by zero vanishes along any morphism whose image misses
the open. It works with complexes of module objects over the pro-étale coefficient ring
`condensedRingObj Λ X` of weil-conjectures, for a commutative ring object `Λ` of condensed
abelian groups. The adic coefficients `Profinite.padicAlgClRingObj ℓ` are a special case.

Notation: `j : U → X` is an open immersion, `g : W → X` a morphism of schemes, `j_!` the
extension by zero `(j)_!open⟦Λ⟧` of module objects, `D(j_!)` its levelwise extension to derived
categories (`Functor.mapDerivedCategory`, which is defined because `j_!` is exact), `g^*` the
pullback `(g)^*⟦Λ⟧` of module objects and `Lg^*` its left derived functor `L((g)^*⟦Λ⟧)`.

## Statements

| Declaration | Statement |
| --- | --- |
| `isZero_leftDerivedUpperStar_obj_of_isZero_homology` | if `g^*` kills every cohomology object `Hⁿ(N)` of a complex `N` on `X`, then `Lg^* N = 0` |
| `isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek` | if the images of `j` and `g` are disjoint, then `Lg^*((D(j_!) M)[a]) = 0` for every complex `M` on `U` and every `a : ℤ` |
| `AlgebraicGeometry.ProEtale.CondensedRing.isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint` | the unshifted case `Lg^*(D(j_!) M) = 0`, proved in `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenClosedConservative` |

The disjointness hypothesis is
`Disjoint (Set.range j.base) (Set.range g.base)`, on the underlying topological spaces.

## Proofs

- `isZero_leftDerivedUpperStar_obj_of_isZero_homology`. The pullback `g^*` of module objects is
  exact, and weil-conjectures identifies `Lg^*` with the levelwise functor `D(g^*)`
  (`ProEtale.CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory`, module
  `WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperLowerStar`). A levelwise
  functor of an exact functor kills a complex whose cohomology objects it kills
  (`isZero_mapDerivedCategory_obj`).
- `isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek`. The `n`-th cohomology object
  of `(D(j_!) M)[a]` is `H^{a+n}(D(j_!) M)` (`Functor.shiftIso` of the cohomology functor), which
  is `j_!` of `H^{a+n}(M)` because `j_!` is exact
  (`Functor.mapDerivedCategoryHomologyFunctorIso`). The weil-conjectures lemma
  `ProEtale.CondensedRing.isZero_upperStar_obj_openImmersionLowerShriek_of_disjoint` says that
  `g^*` kills `j_!` of every module object when the images are disjoint. The first lemma then
  gives the claim.
The two theorems in this module report only `propext`, `Classical.choice` and `Quot.sound` under
`#print axioms`.

This is the derived form of the elementary fact that an extension by zero restricts to zero
on the complement of the open: for `i : Z → X` with image outside `U`, `i^* j_! = 0`. The
lemmas `isZero_mapDerivedCategory_obj` and `mapDerivedCategoryHomologyFunctorIso` used above are
weil-conjectures declarations in the namespace `CategoryTheory.Functor` (module
`WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor`). The module
`Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction` applies the shifted form to
the Fourier kernel at the dual point at infinity.

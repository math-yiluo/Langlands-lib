# Derived pullback comparisons for the λ-adic realization

The functors `condensedPullbackData` and `derivedCondensedPullbackData` use the pullbacks of small pro-étale modules over a condensed coefficient ring, and their total left derived functors. Their specified isomorphisms are the identity and composition comparisons in `AlgebraicGeometry.ProEtale.CondensedRing`. The left unit lemmas express the package unit equations as equalities of components, with transport along \(1_X\mathbin{\gg}g=g\).

`singleComparison` uses `Functor.singleFunctorCompLeftDerivedFunctorIso` to compare pullback of a module in degree zero with placement of its pullback in degree zero. This is the comparison `singleUpperStarIso` for the integral coefficients. The composition proof writes the derived pullback comparison as the derivation of the underived comparison followed by `Functor.leftDerivedFunctorCompIso`. The degree-zero compatibility lemmas for both isomorphisms give the required equality.

`derivedCoefficientComparison` uses the inverse of `derivedUpperStarExtendScalarsIso`. The package theorem `derivedUpperStarExtendScalarsIsoCompCoherence` gives an equation for the forward isomorphisms. The proof precomposes with the forward comparison for the composite and cancels the comparison isomorphisms for the two individual maps. This yields the coherence in the direction used in `ambientPullbackMap`.

Both identity comparisons follow from the corresponding composition comparisons by `PullbackFamily.Comparison.respectsIdentity_of_respectsComposition`, since the component maps are isomorphisms and the left unit equations hold.

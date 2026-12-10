# Rational Borel conjugacy for a split torus Levi

`ParabolicRootPresentation.selected_eq_empty_of_isSplitTorus` proves that a
parabolic root presentation with a split torus Levi has an empty selected set of
simple roots. The closed composite of the Levi and parabolic embeddings
represents the standard Levi functor by the presentation's compatibility
equality. The selected-root weight-space theorem, applied with `dynamicLie`,
makes every selected simple root an actual root of the ambient split torus
factored through this Levi. The Levi's split torus isomorphism makes that
factorization central. Applying `root_restrict_eq_zero_of_isCentral` along the
identity of the ambient split torus makes every such root zero, contrary to its
membership in the relative root set.

`KPSplitTorusLeviBorelConjugacyStatement` gives rational conjugacy to the
standard Borel for parabolics of the general linear group over a number field
whose specified rational Levi is a split torus.
Its proof `exists_kpBorelConjugate_of_isSplitTorus` applies
`StandardParabolicFamily.exists_standardConjugate` to the general linear
standard family. The resulting isomorphism of Levis identifies the standard
Levi at the returned index with a split torus, so the first lemma gives an empty
index. The standard Borel is the index with empty selected set by
`kpBorelIndex_val`. Substituting this equality identifies the parabolic
embeddings after rational conjugation and compares the Levi embeddings through
the parabolic isomorphism. It also identifies the conjugated radical images on
all test schemes.

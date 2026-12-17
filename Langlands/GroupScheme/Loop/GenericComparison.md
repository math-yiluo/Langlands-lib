# Geometric surjectivity for a change of model

Let $J\to H$ be a map of group schemes over $K[[t]]$ inducing an
isomorphism over $K((t))$. The theorem `bijective_loops` proves that the
induced map on $A((t))$-points is bijective for every commutative
$K$-algebra $A$. Indeed `toGeneric` factors the structural map of the
punctured disc through $\operatorname{Spec} K((t))$ by extension of
coefficients. The proof transports the inverse generic isomorphism through
`sectionsEquiv`. Compatibility with composition follows from the base
change equivalence on points.

Suppose both models are smooth. `IsLoopMap` asks that a natural map $p$
on framed torsor classes carry the class of a loop to the class of its
image. This is the compatibility used for maps induced by extension of
structure group. `IsLoopMap.surjective_of_cosets` proves surjectivity on any
test where every target class comes from a loop coset, by lifting a loop
representative through the generic isomorphism. If $H$ is affine,
`IsLoopMap.surjective` deduces surjectivity over every algebraically closed
extension of $K$ from `FieldCosetComparisonStatement`.

This is the geometric point argument of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Lemma 3.8.1, printed p. 48. The result applies to an
arbitrary generic isomorphism of the indicated models. It assumes the
natural map and its action on loops, and makes no surjectivity claim on
arbitrary rings of coefficients without the coset hypothesis.

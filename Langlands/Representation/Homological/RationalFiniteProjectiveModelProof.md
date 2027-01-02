# Finite projective models for rational groups and dynamic Levis

`Langlands.SmoothRep.rationalFiniteProjectiveModel` proves
`RationalFiniteProjectiveModelStatement` from [RegularResolution](RegularResolution.md).
Let $G$ be connected reductive over a nonarchimedean local field $k$. For
$H=G(k)$ or the subgroup of $G(k)$ centralizing a cocharacter, every
finite-length smooth complex representation of $H$ has a bounded resolution
by projectives in the full smooth category. Each term is finitely generated
over $\mathbb C[H]$. Lean records the resolution as an injective resolution
of the opposite object, with zero terms above some finite degree.

The proof applies
[`rationalFiniteProjectiveModel_of_dimension`](RationalFiniteProjectiveModelReduction.md)
to two results. First,
[`rationalProjectiveDimensionStatement`](RationalProjectiveDimensionProof.md)
gives a common finite bound on projective dimension for all smooth
representations of $G(k)$. Second,
[`finiteProjectiveModelOfDimension`](FiniteProjectiveModelProof.md)
uses such a bound and Noetherianity of the smooth category to construct a
resolution with finitely generated terms for each finitely generated object.
The reduction supplies Noetherianity by `smoothRepNoetherianCategory`.
Finite length gives the required finite generation because the underlying
group algebra module is Noetherian.

For a cocharacter $\chi$, `dynamicCentralizerReductive` allows the same
argument on the group scheme representing its centralizer.
`rationalPointSubgroupHomeomorph` identifies the rational points of that
scheme with the actual centralizer subgroup equipped with the subspace
topology. Pullback along this topological group isomorphism preserves finite
generation. The reduction then transports the entire resolution back by the
inverse equivalence, preserving projectivity, finite generation and the
vanishing above the bound.

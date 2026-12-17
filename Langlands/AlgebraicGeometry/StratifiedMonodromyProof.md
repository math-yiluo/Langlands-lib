# Monotonicity of the marked inertia and monodromy pair

This is the stratified family argument of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 5.4.3 through §5.4.6, in the setting of [the marked cover statement](StratifiedMonodromy.md).

1. [Geometry of the family](StratifiedMonodromyGeometry.md) gives a reduced curve family after any change of parameters. The simultaneous normalization is an isomorphism on the marked regular open, so the mark lifts uniquely.
2. For any such lift, [constancy on strata](StratifiedMonodromyConstancy.md) applies the connected-family normalization theorem over the inverse image of each stratum. The resulting function $F$ gives the pair at every geometric point, and each stratum has a rational representative upstairs.
3. For $i\le j$, choose rational representatives of $i$ and $j$. [Comparison of components](StratifiedMonodromyComponents.md) and [propagation of pointed tests](StratifiedMonodromyTests.md) give the stabilizer inclusion and inclusion for each fixed pointed finite étale test. [Detection of inertia](StratifiedMonodromyInertia.md) at the representative of $j$ supplies a single test that yields the inertia inclusion as well. Replacing the two pairs by their values under $F$ proves monotonicity.
4. The frontier result `monotone_loci` applies to the product order on the subgroup pairs. Each lower locus is closed, and removing the strict lower locus gives a locally closed exact locus.

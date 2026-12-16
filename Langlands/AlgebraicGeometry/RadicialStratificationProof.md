# Finite radicial restrictions on a frontier stratification

`Langlands.AlgebraicGeometry.radicialStratification` proves
`RadicialStratificationStatement` in arbitrary universe `u`. The
[statement](RadicialStratification.md) isolates the scheme argument behind
Ngô (5.3.3). Let $f:X\to Y$ be locally of finite type and quasi-compact,
with $Y$ Noetherian. Assume that $f$ induces a bijection on points valued
in every algebraically closed field in this universe.

## Testing the morphism and its diagonal

For each $y\in Y$, the canonical map from the spectrum of an algebraic
closure of $\kappa(y)$ lifts to $X$. Evaluating a lift at the unique point
of the spectrum gives a preimage of $y$. The lemma
`surjective_of_geometric_lifts` uses only surjectivity on geometric points.

Apply the same lemma to the diagonal $X\to X\times_Y X$. The projections
of a geometric point of the fibre product have equal composites with
$f$. Injectivity on geometric points makes the projections equal, so either
projection gives a lift along the diagonal. By
`UniversallyInjective.iff_diagonal`, surjectivity of the diagonal gives
universal injectivity of $f$. Local quasi-finiteness follows from
`LocallyQuasiFinite.of_injective` and local finite type.

## Finding the pieces

The property assigned to a subset of $Y$ is that it is the image of an
immersion $k:B\to Y$ with $B$ integral and $X\times_Y B\to B$ finite.
To verify `HoldsOnGenericPieces`, take an irreducible closed subset $Z$.
The subscheme $i:T\hookrightarrow Y$ defined by its vanishing ideal has
image $Z$ and is integral by `Scheme.isIntegral_subscheme_vanishingIdeal`.

In `exists_finite_chart`, choose a nonempty affine open chart
$\operatorname{Spec} R\to T$ and a minimal prime $\mathfrak p$ contained
in the prime of a point of this chart. The projection after base change
to this chart is quasi-compact, locally of finite type and universally
injective. Its injectivity gives both local quasi-finiteness and, by
`isSeparated_of_injective`, separatedness. Thus the generic finiteness
[theorem](Morphisms/GenericFiniteness.md)
`GenericFiniteness.exists_not_mem_isFinite_morphismRestrict_basicOpen_of_mem_minimalPrimes`
gives $r\notin\mathfrak p$ over whose basic open the projection is finite.
The open $B=D(r)$ contains $\mathfrak p$, so it is nonempty and integral.
The lemma `finite_on_open` pastes the restriction and base change squares
and transports finiteness across the resulting pullback isomorphism.
This gives finiteness for the projection along the composite $k:B\to T\to Y$.

Because $i$ is an embedding, the image of $k$ is $Z\cap U$ for some open
$U$ of $Y$. For every open $V\subseteq U$ meeting $Z$, the open subscheme
$k^{-1}(V)$ has image $V\cap(Z\cap U)=Z\cap V$. It is therefore nonempty
and integral. Restricting the finite projection and applying
`finite_on_open` again gives the required finiteness for this smaller piece.

The underlying space of $Y$ is Noetherian. The first part of
`Langlands.Topology.frontierStratification` supplies a finite frontier
stratification on which the property holds. Choose the integral schemes
and immersions for its labels. Surjectivity and universal injectivity of
each projection follow by base change from $f$. The inverse images are the
scheme fibre products themselves, with any nilpotents retained.

# Ind-finiteness of the affine Grassmannian of a smooth affine group

`Langlands.Ngo.SmoothAffineGrassmannianIndFiniteTypeStatement` is a
proposition at universe `u`. This file states it and does not prove it.

It quantifies over a finite field $k$, a field $K$ with a structure of
finite-dimensional $k$-algebra, and a group scheme $J$ over
$\operatorname{Spec} K[[t]]$ whose structure morphism is smooth and affine.
It asserts that the functor

$$A \longmapsto \texttt{grassmannian}\ J\ (K \otimes_k A)$$

on commutative $k$-algebras, the composite of
`Langlands.CommAlgCat.extendScalars` with
`Langlands.GroupScheme.Loop.grassmannian J`, has a presentation $P$
(`Langlands.IndSchemePresentation`) whose stages are of finite type over
$k$ (`P.FiniteType`: each structure morphism is quasi-compact and locally of
finite type). The transitions are closed immersions, as in every
`IndSchemePresentation`, and the tests $A$ are arbitrary commutative
$k$-algebras. Projectivity of the stages is not asserted and fails in
general, for instance for a torus.

## Correspondence with the source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.3, pp. 41–42. For $a \in \mathfrak c^\heartsuit(\mathcal O_v)$,
$J_a$ is the pullback of the regular centralizer, a smooth commutative
affine group scheme over $X_v$. The Picard groupoid $\mathcal P_v(J_a, S)$
of $J_a$-torsors on $X_v \hat\times S$ with a trivialization on
$X_v^\bullet \hat\times S$ is discrete, and the functor of its isomorphism
classes is asserted on p. 42 to be represented by an ind-scheme in groups
over $k$. With the conventions explained in
`Langlands.Ngo.ReductiveGrassmannianIndProjectiveStatement` ($K = k_v$,
$\mathcal O_v = K[[t]]$, $\mathcal O_v \hat\otimes_k A = (K\otimes_k A)[[t]]$),
that functor is the one of this proposition with $J = J_a$. The proposition
concerns the underlying functor of sets; the group structure is not part of
it.

The same representability is used for the other smooth affine group schemes
of finite type that Ngô substitutes for $J_a$: the finite type Néron model
$J_a^\flat$ of §3.8, pp. 48–49, which is affine as the fixed points of a
finite group in a Weil restriction of a torus, and in §8.2 the smooth group
schemes $J'_a$ with connected fibres and a map $J'_a \to J_a$ that is an
isomorphism on the generic fibre. Such a $J'_a$ is affine when it is
separated, by Raynaud's criterion
(`Langlands.GroupScheme.DvrGenericAffinenessStatement`, since its generic
fibre is that of $J_a$). The proposition assumes only smoothness and
affineness of $J$, the hypotheses that these applications supply.

Differences in scope, all making the statement apply more widely: the
printed definition tests with Noetherian affine $k$-schemes, and the group
need not be commutative or come from a regular centralizer. The
characteristic hypothesis $p > 2h$ of Ngô's local setting is not needed here
and is not assumed.

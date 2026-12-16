# A fine moduli problem for simultaneous normalizations

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), pp. 91–93, uses the space of simultaneous normalizations of
spectral curves and its equivariant analogue for cameral covers. The
following formulation isolates the underlying problem for covers, before
imposing equivariance. All declarations here are in
`Langlands.AlgebraicGeometry`.

## The family and its test objects

`IsGenericallyEtaleCurveCover q x` concerns $Y\xrightarrow{q}X
\xrightarrow{x}A$. The map $x$ is smooth and projective with nonempty
geometrically connected fibres of pure dimension one. The map $q$ is a
finite flat surjection. There is one open in $X$, dense on every fibre over
$A$, over which $q$ is étale. In the intended examples $X$ is the product
of a fixed curve with the parameter space, and this open comes from the
regular semisimple locus.

Write $y=xq$. For any $a:S\to A$, `NormalizationFamily y a` consists of a
scheme $Z$ and a simultaneous normalization $\xi:Z\to Y\times_A S$ for
the projection to $S$ as in `Langlands.AlgebraicGeometry.SimultaneousNormalization`.
The composites with the two projections are `toFamily` and `proj`.

`M.IsCartesian N t v` is the relation giving change of base between such
objects. The map $t$ on test schemes respects their parameters, $v$ on
source curves respects the maps to $Y$, and the square formed by $t,v$
and the two maps `proj` is a pullback. Over an identity of test schemes
these arrows are exactly the isomorphisms over the pulled back target.

## Representability

`NormalizationModuliStatement` asserts that for this class of covers over
a Noetherian $A$ there exist a separated finite type map $p:B\to A$ and
an object $N$ over $p$ satisfying `N.IsUniversal`.

1. Every $r:R\to B$ admits a cartesian pullback of $N$ over $pr$.
2. For every $c:R\to A$ and every object $M$ over it, there is exactly
   one pair $(r,v)$ giving a cartesian arrow from $M$ to $N$.

The second condition includes uniqueness of the identification of the
normalizing curve. Both conditions concern arbitrary test schemes, including
nonreduced ones. Together they express the universal family property of
the fine moduli scheme, with the pullback comparison made explicit.

This generalization of the spectral assertion on p. 91 and intermediate
step toward Proposition 5.2.1 is a derived statement. The finite flat
cover viewpoint suggests a bounded construction. If $F=q_*\mathcal O_Y$,
the trace pairing embeds $F$ in $F^\vee$ on account of generic étaleness
in every fibre. A simultaneous normalization gives an intermediate algebra
on the relative curve, and the quotient $F^\vee/F$ has support finite
over the parameters. A construction by submodules must enforce algebra
closure and smoothness and verify the universal property over all bases.
The statement itself uses only schemes and cartesian arrows.

# Scheme models for fppf sheaf torsors under affine groups

`PresheafTorsor.Fppf.representabilityStatement` proves the representability
statement of `Langlands.GroupScheme.TorsorSheafModel`. Let $S$ be any scheme
and let $G\to S$ be an affine, flat group scheme locally of finite
presentation. Every fppf sheaf torsor $P$ under $G$ is represented by an
$S$-scheme $X$ with affine, flat, locally finitely presented and surjective
structure morphism.

## Trivialization by a section

For $q:U\to S$ and $x\in P(U)$, `representationOfSection` represents the
restriction of $P$ to schemes over $U$ by $G\times_S U$. For any test
scheme $T\to U$ the correspondence is

$$
\operatorname{Hom}_U(T,G\times_S U)
  \simeq \operatorname{Hom}_S(T,G)
  \xrightarrow{\ \sim\ } P(T),\qquad g\longmapsto g\cdot x|_T.
$$

The first bijection is the adjunction `Over.mapPullbackAdj`. For the
second, `orbitEquiv` uses simple transitivity. Its inverse sends $y$ to
`Action.diff` applied to $x|_T$ and $y$, the unique element taking the
first section to the second. The projections to $U$ commute with maps
of test schemes, so functoriality of restriction and naturality of the
adjunction and action give naturality of the composite.

## Descent over the base

Apply `P.locallyNonempty` to the identity of $S$. The equivalence
`Sieve.overEquiv` gives an fppf covering sieve on $S$. For each arrow
$q:U\to S$ of this sieve, `hasSection` recovers a section over $U$ by
identifying $q$ followed by the identity with $q$. Choose one such
section for each arrow and use the preceding trivialization. The
projection $G\times_S U\to U$ inherits affineness, flatness and local
finite presentation by base change. It also inherits surjectivity since
the unit section makes $G\to S$ surjective.

These models and the sheaf condition are the inputs to
`FppfTorsor.DescentModel.exists_representation`, which gives a global
representing scheme $X$ with flat, locally finitely presented and
surjective structure morphism. `PresheafTorsor.Action.realize` transports
the action to $X$, making it a scheme torsor. Its projection is affine
by `FppfTorsor.affine`, which uses the torsor isomorphism
$G\times_S X\simeq X\times_S X$ and descent of affineness. The argument
uses only the fppf section sieve and requires neither smoothness of $G$
nor a global or étale local section of $P$.

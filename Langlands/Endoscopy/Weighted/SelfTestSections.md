# Generic sections and restriction on the ground field test

Let $f:T\to S$ be a scheme map, $H$ a group scheme over $S$, and
$e:f^*H\simeq J$ an isomorphism over $T$. Given a test $V$ over $T$
identified over $S$ with a test $U$, `liftSections` takes a section of
$H$ over $U$ to a section of $J$ over $V$. It is a group isomorphism
by precomposition with the test isomorphism, `baseChangePointsEquiv`
and `isoPointsEquiv`. `liftSections_down` recovers the precomposition
by projecting back to $H$.

Suppose $U\to S$ is monic, and another pair of identified tests maps
to $U$ and $V$ respectively. The two resulting maps to $U$ over $S$
must agree. Thus `liftSections_restrict` follows from naturality of the
base change equivalence and associativity of composition.

For an integral curve $X$ smooth of relative dimension one over a field
$k$, take the family at the test $k$ over itself. Its projection to $X$
is an isomorphism. `genericProjection` compares the generic tests using
the stalk map at the generic point and `Scheme.SpecMap_stalkMap_fromSpecStalk`.
With $f$ this projection and $e$ as above, `liftRational` is the resulting
isomorphism of groups of rational points.

Suppose $k$ is algebraically closed, $X$ separated and topologically
Noetherian, and coordinates are chosen. At any closed point, identify
the puncture in `closedDiagram` over $X$ with a test mapping to the
generic test of $X$. Then `liftRational_restrict` identifies restriction
along that map with restriction along the field leg of `closedDiagram`.
This uses the monomorphism from the spectrum of the generic stalk to $X$.

# Closed embeddings via the stages of a closed subfunctor

`Langlands.IndSchemePresentation.geometricClosedEmbedding` proves
`GeometricClosedEmbeddingStatement`. Continuity follows from `geometricContinuity`,
and injectivity is part of `IsClosedImmersionOnAffines`. It remains to show that
images of closed sets are closed.

Use `ClosedSubfunctor.presentation` for the source, which leaves the topology
unchanged by `geometricContinuity`. At each target stage $X$ the corresponding
source stage is a closed subscheme $i:Y\to X$. A closed set of source points
cuts out, on $Y(K)$, the inverse image of a closed subset $W$ of $|Y|$. The
proof shows that the image cuts out exactly the inverse image of $i(W)$ on
$X(K)$.

Indeed, if the value of a rational point lies in $i(W)$, pull back $i$ along
that point. The pullback is a surjective closed immersion into the reduced
scheme $\operatorname{Spec} K$, hence an isomorphism. The lift has value in
$W$ by injectivity of $i$. Conversely, a point of $X(K)$ in the image factors
through $Y$ by `ClosedSubfunctor.mem_range_iff_le_ker` and `liftClosedPart`.
Injectivity on functor points identifies the lift with the specified source
point, so its value belongs to $W$. Now $i(W)$ is closed, which proves closedness
in the final topology. This gives the topological consequence of the closed
immersion used in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.9.5, p. 52.

# Finite torus tests in ambient coordinates

Let \(S\) be a finite set of finite places of a number field \(K\), and
suppose \(d\in K\) stays nonsquare at each of them. Write \(T_v\) for
the corresponding norm-one torus of local points. In the notation of
`RealSheets.ProductRows.Arithmetic`, the map `localCoords` sends
\(\prod_{v\in S}T_v\) into \(\prod_{v\in S}(K_v\times K_v)\) by taking
the two coordinates of each quadratic element.

`FiniteSheets.topologyAt` uses the canonical topology of the p-adic
field used for local transfer. `compact_atPlace` follows from
`torus_compact`, and `embedding_atPlace` transports `coords_embedding`
using `CompletionPadic.completion_topology_eq`. With `topologyAt` as a
local instance, `Mixed.compact_finitePoints` and
`Mixed.localCoords_closedEmbedding` follow from compactness of the
product, coordinatewise continuity and injectivity, and the Hausdorff
property of the ambient space.

`Mixed.tensor` is the Schwartz–Bruhat pure tensor on the product of
tori. `exists_extension` transports it along the homeomorphism to the
closed image and applies `SchwartzBruhat.closedRestrictionSurjective`
in the locally compact totally disconnected ambient space. `ambient`
chooses an extension with
\[
  \operatorname{ambient}(g)(\operatorname{localCoords}(w))
     =\prod_{v\in S}g_v(w_v).
\]
This equality holds simultaneously on the entire product. The extension
can depend on the pure family and need not be unique away from the image.

Conversely, `exists_expansion` applies `SchwartzBruhat.span_piTensor`
and evaluates the resulting finite linear combination pointwise.
`exists_restriction` specializes it to the pullback of any ambient
Schwartz–Bruhat function. That pullback is locally constant by continuity
of `localCoords` and has compact support by compactness of the domain.
Thus finite sums of the pure finite tests and restrictions of ambient
tests give the same functions on the norm-one locus.

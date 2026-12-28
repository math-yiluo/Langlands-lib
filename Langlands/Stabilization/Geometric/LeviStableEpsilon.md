# Global stable epsilon maps on the central height domain

Arthur, *A stable trace formula III*, §3, pp. 39–41, uses two different
domains in the stable epsilon construction. The auxiliary term uses
ordinary test functions in the indicated span. The principal term uses
the intersection with the unstable space. This module implements the
passage from local projected orbital quotients to the global stable
Hecke quotient on these two domains.

Fix the measured local tests, compatible central tori, a set of places
containing the archimedean ones, and distinguished places in the splitting
coordinates of every component. For each global regular stable class
\(\delta\), choose measured local indices on its projections. The local
`projectedTests` use the finite rows weighted by \(r_{\delta,i}^{-1}\).
The comparison assumes that the box of projections is admissible and
that the ratio of product to basis normalization is
\(a_\delta\prod_i r_{\delta,i}(p_i)\) at each allowed tuple \(p\).

The output `stableTarget` is the Hecke space on the central height
domain modulo the basis's stably null subspace. The map `scaledRead`
multiplies its regular stable sums by \(a_\delta\). These scalars are
units, so the injectivity of `stableRead` implies the injectivity of
`scaledRead`. Given a linear lift of a table \(Y\) of tensor values,
`stable_output` restricts it to central height and takes its stable
class. By `stableSpan_read` its scaled regular values are
\(Y(x)(\delta,\ldots,\delta)\). This equation alone determines the
stable output uniquely. The conclusion retains a linear lift realizing
the full table, including the entries away from the diagonal.

For a product evaluation of the source tests, suppose the ordinary
local maps have compact lifts and the distinguished ones admit lifts
with compact projected support in the sense of `rowProjected`.
`stable_auxiliary` obtains the full table from `LeviEpsilon.epsilon`
on the span `globalZero`. For `stable_principal` suppose the source
map \(q\) acts on products as the tensor of the local maps \(\sigma_i\).
Ordinary local maps must kill \(\ker\sigma_i\) in the projected quotient.
The distinguished maps are required only on \(J_v\cap\ker\sigma_v\).
`LeviEpsilon.unstable` gives the full table on
\(\mathrm{globalZero}\cap\ker q\). Both proofs then apply `stable_output`.

The conclusions concern existence and uniqueness with prescribed
regular values. Identifying an independently specified singular
stable distribution with a product of local distributions requires
a further comparison.

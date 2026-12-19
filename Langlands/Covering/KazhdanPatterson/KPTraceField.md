# A varying smoothing operator in the spectral integrals

`KPTraceField` packages a field $S(x)$ of bounded operators on a complex
Hilbert space and a real bound $c(x)$. The field is almost everywhere
strongly measurable on each vector. Almost everywhere $S(x)$ is trace
class with trace pairing bounded by $c(x)$.
`of_product` supplies these bounds for $X(x)Z(x)^*$ from the two
Hilbert–Schmidt norms using `HasTracePairingBound.of_hilbertSchmidt`,
assuming measurability on vectors for the product.

`traceSummable` applies to pairwise orthogonal closed separable subspaces
$W_i$. Write $S_i(x)$ for compression to $W_i$. On each block suppose
$B_i(x)$ is measurable in matrix coefficients up to null sets and satisfies
$\|B_i(x)\|\le b(x)$ almost everywhere with $b$ nonnegative almost everywhere.
If $b(x)c(x)$ is bounded above almost everywhere by a common integrable
function, then $B_i(x)S_i(x)$ is trace class almost everywhere per label,
its trace is integrable and the absolute trace integrals are summable.

This is a consequence of `HasTracePairingBound.sum_norm_compression_le`
and `KPTraceSummable.coefficient`. A countable Hilbert basis of each block
gives the trace almost everywhere as a series of measurable coefficients.
For a finite set of blocks the ambient pairing estimate bounds the sum of
absolute traces outside a finite union of null sets. The singleton bounds
prove integrability and integrating the finite bounds gives summability.
This derivation allows arbitrary label sets and does not require a
measurable choice of trace pairing bounds.

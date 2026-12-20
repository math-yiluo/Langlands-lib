# Detecting vanishing with a truncated cone

`perverseOrthogonality` proves `PerverseOrthogonalityStatement` using
`geometricBounds`, `geometricTruncation` and `arithmeticVanishing`.

Consider a distinguished triangle
$K\xrightarrow{f}M\to L\to K[1]$ with $K$ in degrees at most $n$
and $M$ in degrees at least $n$. When $f=0$, the map
$M\to\tau_{\ge n}L$ is invertible. Indeed, exactness gives a retraction
$L\to M$, which descends through $\tau_{\ge n}L$. To prove that the
other composite is the identity it suffices to precompose with the
projection from $L$. The resulting difference factors through $K[1]$,
which is in degrees at most $n-1$, so orthogonality kills it.

`eq_zero_of_map_eq_zero_at_cut` applies this observation to the image
of the triangle under a triangulated functor which reflects isomorphisms
and commutes with the lower truncation and its projection. If the image
of $f$ is zero and the image objects satisfy the indicated bounds, the
map $M\to\tau_{\ge n}L$ must already have been invertible. Its composite
with $f$ is zero, so $f$ is zero.

Geometric pullback has these properties for the middle perverse
structures on the arithmetic and geometric schemes. A strict weight
gap gives vanishing after pullback by `arithmeticVanishing` with shift
zero. We remove that shift by the canonical isomorphism and apply
detection. The universal properties of the two truncations give the
three remaining vanishings.

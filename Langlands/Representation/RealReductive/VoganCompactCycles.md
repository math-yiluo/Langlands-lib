# Compact type projections on cycles of a parabolic complex

Let $Q$ be a theta-stable parabolic, $E$ a nonnegative chain complex of
modules for its parabolic pair, and $\mu$ a compact type for the Levi.
Write $T^-$ for `Q.untwistedLevi T`, restriction to the Levi with the
inverse determinant of the full nilradical. A `CompactCycleMap` in degree
$n$ is an intertwiner from $E_n^-$ to $\mu$ for the maximal compact
subgroup of the Levi. It kills the image of $d_n:E_{n+1}\to E_n$ and
maps the cycles onto $\mu$. In degree zero every vector is a cycle.

`compactCycleMap_of_projection` produces such a map given a surjective
compact intertwiner from $H_n(E)^-$ to $\mu$. The inclusion of cycles and
the homology quotient remain equivariant after the common determinant
twist. Pull back the given projection along the quotient and extend it
from cycles to the whole term. The extension vanishes on boundaries by
`toHomology_eq_zero`. Surjectivity on cycles follows from surjectivity
of `toHomology` and of the original projection.

The extension uses `KFiniteDual.isSemisimpleModule` on the ambient module
and the extension property for modules over the complex group algebra.
The same argument applied to the identity on a compact type yields
`VoganCompactType.exists_surjective_intertwiner_of_occursIn`, since a
nonzero intertwiner from the type is injective.

These are internal consequences of compact semisimplicity and the pair
module homology construction. They allow compact type tests on nilradical
homology to be applied on the chain complex in the summand comparison
for Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.15, printed pp. 420–421.

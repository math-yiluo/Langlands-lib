# The adjacent sum for prescribed coefficients

`IsScalarExtensionInduction` describes the finite-index model induced
from a representation of a subgroup $H$ extended to $U$, with a given
element $c$ of $U$ acting by a prescribed scalar. This is the induction
part of `IsWallLeviLimit` separated from the hypotheses about connected
limits. It allows a comparison of the full coefficient spaces without any
irreducibility assumption on the induced representations.

Suppose each element of $U$ has the form $x$ or $xc$ for $x$ in $H$.
An isometric intertwiner on $H$ also intertwines the extensions with the
same scalar at $c$. Acting by the intertwiner at every coset gives an
isometric intertwiner of the finite-index models. Indeed, the two actions
use the same permutation and evaluate their extensions at the same cocycle.

`wallLeviLimit_equiv` applies this observation with the identity component
of the zero Levi and the central involution associated to the wall.
`hasUniqueLimitModule` gives the equivalence of the connected Harish-Chandra
modules with fixed parameter and positive roots. Unitarity, irreducibility
and admissibility give an isometric intertwiner on their Hilbert spaces by
`exists_linearIsometryEquiv_of_harishChandraEquiv`.

Under the hypotheses of `exists_adjacentSum_of_regularOnCompactRoots`,
`adjacentSum_of_wallLeviLimit` proves unitarity and the same adjacent sum
for any prescribed `IsWallLeviLimit` coefficient in the indicated universe
`max u v w`. The ambient group is connected and satisfies the real points
hypothesis. The parameter is dominant, shifted integral, regular on compact
roots and zero on the simple wall. The positive system is obtained by
adjoining that root to the specified finite set. The split part is the one
associated to the real Cartan and the wall extension has finite quotient.
The coefficient equivalence induces an isometry of normalized inductions
at exponent zero. Composing the summand embeddings with that isometry
preserves orthogonality, equivariance and surjectivity of the sum.
`hasCayleyDecomposition_of_wallLeviLimit` realizes the two unitary fine
limits as transformed inductions using the full Levi.

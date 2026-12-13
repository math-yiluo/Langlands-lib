# Uniform estimates from individual regular centralizers

`HasRealAdjointCartanBounds f` asks for a local upper bound at zero on the
centralizer of each regular element. Both the bound and the neighborhood may
depend on that element. `IsRealAdjointFlowInvariant.bounded_of_cartanBounds`
proves a single upper bound near zero on the regular locus for functions
invariant under all real adjoint flows, assuming the radical is central.
This is the Lie algebra step for passing from individual Cartan estimates
to estimates on an exponential slice.

## Restriction to a centralizer

Let $Z$ be the centralizer of $s$ with semisimple adjoint action. The inclusion
intertwines adjoint exponentials, so the restricted function remains invariant.
For $x$ regular in $Z$, take $t$ small and nonzero. The transverse determinant
at $s+tx$ is nonzero for sufficiently small $t$ by continuity, and the
centralizer discriminant at $s+tx$ is nonzero by central translation and
homogeneity. The discriminant factorization gives ambient regularity of
$s+tx$. Every vector of $Z$ commuting with $x$ commutes with $s+tx$, so the
bound on the ambient regular centralizer restricts to the required bound.

## Descent in dimension

A bound on the center follows from any regular centralizer. By
`RealAdjointDirectionalBound` it remains to bound small central translates
of small multiples of points near each direction with nonnilpotent adjoint
action. Take $s$ to be the adjoint Jordan semisimple element of the direction.
Then $Z$ has strictly smaller dimension and central radical, so the induction
hypothesis gives a common regular bound in $Z$.

The affine slice chart writes nearby directions as products of adjoint
exponentials applied to vectors in $Z$. These products fix central translates
and commute with scaling. The corresponding translated and scaled vector in
$Z$ tends to zero as the translation and scale tend to zero. To express this
continuously in ambient coordinates, the proof uses a linear left inverse of
the inclusion of $Z$. Ambient regularity implies regularity in $Z$ by the
discriminant factorization. Invariance now transfers the induction bound,
which proves the directional estimate and completes the induction.

# Inducing families of connected limits with a common wall sign

Fix a real Cartan root triple and a parabolic pair $Q$ with split part
from the given Cartan. Write $T$ for the inverse Cayley Cartan, $\beta$
for the inverse Cayley root, $M$ for the zero Levi and $H$ for its identity
component. For a finite set $S$ let $\Delta=\{\beta\}\cup S$.

`IsConnectedWallTerm` collects the data on $H$ used to apply the
compact-regular wall formula. The positive system $\Delta$ has simple root
$\beta\notin S$, the dominant parameter $\lambda$ pairs to zero with
$\beta$, $\lambda-\rho(\Delta)$ is analytically integral and $\lambda$ is
regular on compact roots. The residual sign equals the given scalar $b$.
The representation is a unitary limit for the induced connected Levi
parameter and positive system.

Suppose the ambient group is connected, $T$ is compact, and a representation
of $M$ is given as finite-index induction of a scalar extension of a
representation of $H$. Suppose also that this last representation splits as
an orthogonal sum of irreducibles satisfying `IsConnectedWallTerm` with the
same $b$. The sets $S$ and parameters may vary by summand.

`exists_wallBlocks_of_connectedWallTerms` constructs a block on $M$ for
each summand. The residual sign has square one by `wallResidualSign_sq`.
If the sign element is in $H$, its scalar action descends to the summand
by equivariance and injectivity. These two facts suffice to form
`wallLeviRepresentation`. Its finite coset model supplies the required
extension for `IsScalarExtensionInduction.orthogonalBlocks`, which proves
that the constructed blocks exhaust the given representation orthogonally.

On full real points, `exists_adjacentSum_of_connectedWallTerms` induces
these blocks at zero. Apply `exists_adjacentLimits_of_wallLeviLimit` to each
and refine the induced block splitting. Each resulting pair consists of
unitary irreducible fine limits with the original $T$ and $\lambda$. The
Boolean coordinate selects $\Delta$ for true and its reversal at $\beta$
for false. The proof gives an orthogonal sum and allows repeated terms.

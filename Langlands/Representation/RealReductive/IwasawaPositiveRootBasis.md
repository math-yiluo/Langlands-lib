# A positive restricted root basis

For any Iwasawa coordinates \(d\), `PositiveRootBasisStatement` gives
a basis of the corresponding Iwasawa nilpotent Lie algebra consisting
of joint eigenvectors for the adjoint action of the split Lie algebra.
Each eigenvalue is a linear form that is positive on the regular
direction of \(d\). Their sum, with each basis vector contributing once,
is twice \(d.\rho\).

The `positiveRootBasis` proof restricts the commuting adjoint operators
to the Iwasawa nilpotent space. The regular trace inner product makes
these operators symmetric, so their joint eigenspaces span the space.
The disjointness of distinct eigenspaces of the regular direction
forces its eigenvalue on each selected vector to be positive. Taking
the trace in this basis gives the formula for \(2\rho\). This is the
linear algebra of the restricted root decomposition used in Wallach,
*Real Reductive Groups I*, §2.1.6, pp. 44–45.

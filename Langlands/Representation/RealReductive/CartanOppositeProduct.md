# Opposite root orderings and the local Weyl bound

For the Weyl normalization of character estimates see A. W. Knapp, *Representation Theory of Semisimple Groups* (1986), printed pp. 434–435 and 462. This local version uses the radial equations on regular test germs and a diagonalized translated slice. The group is modeled on a finite-dimensional real normed space. The complex Cartan dimension is assumed to equal the generalized adjoint fixed dimension at regular points.

`SortedWeightBasis.reversed` sorts the basis at $-X$ by reversing the order at $X$. The negative indices in this new ordering correspond to the positive indices in the original one. Thus the product of the two negative factors, for arbitrary scalar data transported under the reversal, is the product over all nonzero weights.

For an adjoint action fixing the Cartan pointwise, all the zero weight vectors are fixed. They span precisely the Cartan because the coordinates of a Cartan element vanish at all nonzero weights. Hence the shifted adjoint characteristic polynomial contains a factor $T^d$, where $d$ is the Cartan dimension. Diagonalization identifies its degree $d$ coefficient with the product of $1$ minus the adjoint eigenvalues on all nonzero weights. This calculation includes the case where that coefficient vanishes.

`exists_bound_shiftedAdjoint_cartanSlice` uses this coefficient to recognize the regular points and applies `exists_bound_cartanChamberProduct` to both orderings. Intersecting the two neighborhoods and multiplying the estimates bounds the absolute shifted coefficient times the square of the norm of the eigenfunction. Taking square roots gives the result. No comparison of eigenvalue magnitudes at the base point is required.

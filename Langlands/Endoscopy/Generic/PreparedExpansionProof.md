# Proof of the expansion on a prepared fiber

`measurePreserving_of_pairing` proves that the action of a fixed group element preserves additive Haar measure. Pair the difference between the image of a sum and the sum of the images with an arbitrary vector. Surjectivity writes that vector as another image, so invariance and bilinearity give zero. Nondegeneracy gives additivity. Commutation with scalars now makes the action a linear equivalence $E$.

In a finite basis, invariance gives $E^{\mathsf T} B E=B$ for the matrix $B$ of the pairing. Take determinants and cancel the nonzero determinant of $B$. Thus $\det(E)^2=1$, so $\det(E)$ is $1$ or $-1$ and has valuation one. The linear Haar scaling formula gives the asserted measure preservation.

`preparedExpansion` uses `InvariantFiber` from `GermPreparation` for the finite cone and both square homogeneity assertions. Rewrite the fiber as $N$ and apply `Tempered.localHowe` with the measure preservation just established, chart equivariance on overlaps, pairing invariance and the assumed bounds. This supplies both families of coefficients and `AtOne`. The second part of `GermPreparation` applied to these coefficients gives all the remaining conclusions about the resulting model.

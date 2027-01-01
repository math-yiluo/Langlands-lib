# Linear coordinates for both Heisenberg subgroups

These coordinates are derived from the matrices in `ArchimedeanWallHeisenbergTorus`. The real-linear map `upperLog` takes $(z,t)\in\mathbb C\times\mathbb R$ to
$$
X=\begin{pmatrix}
0&-\bar z/\sqrt2&-it\\
0&0&-z/\sqrt2\\
0&0&0
\end{pmatrix}.
$$
The map `lowerLog` gives $-X^*$. Direct multiplication identifies this matrix with $BXB$ for the special unitary Weyl matrix $B$, the Gram matrix of the model.

The cube of $X$ vanishes. Uniqueness of the sum of the exponential series gives $\exp X=1+X+X^2/2$ by dropping all terms of degree at least three. Comparing entries gives `upperMatrix` with the quadratic correction in the top right corner. Conjugating the exponential by $B=B^{-1}$ gives `lowerMatrix`.

`Triple.upper` and `Triple.lower` are the real-linear inclusions of these coordinates on the signed columns. The exponential identity of `Corner` identifies their exponentials with the images under `Triple.hom`. This also preserves the negative adjoint relation.

`Triple.chart` constructs a `CoordinateChart` for the quasi-split unitary matrix group when the readout is the ambient matrix, the split element has the specified opposite entries, and the linear coordinates of the two supplied inversion frames agree with these inclusions. The reverse exponential readout gives the frame identities. The compact and split identities use `ArchimedeanWallHeisenbergTripleTorus`. This construction requires the matching linear frames as inputs.

# Matrix height after scalar correction

For a positive rank general linear group, `determinantAdjustedHeight` adds the absolute logarithm of the determinant norm to `BaseChange.matrixHeight`. This auxiliary height is continuous because the determinant norm is locally constant. Subadditivity follows from the triangle inequality for the logarithmic term and subadditivity of the matrix height.

If $g a I$ has determinant of norm one, then $|\log |\det g|| = r |\log |a||$. The scalar matrix and its inverse have entries bounded by $|a|$ and $|a|^{-1}$ respectively. Hence the adjusted height of $g$ bounds the ordinary matrix height of $g a I$.

`exists_matrixHeight_cartan_bound` applies this observation to a product of a compact factor, a point on a positive lattice, a member of a finite set and a second compact factor. Take a common upper bound $C$ for the adjusted height on the compact set, the finite set, the lattice generators and the identity. Subtracting a single generator at a time gives the lattice bound $C(1+\sum_i d_i)$ by induction. Subadditivity now gives the claimed linear estimate with constant $1+4C$ after the scalar correction. The estimate uses only the monoid homomorphism on the positive orthant, so it also applies to the projection of a covered lattice.

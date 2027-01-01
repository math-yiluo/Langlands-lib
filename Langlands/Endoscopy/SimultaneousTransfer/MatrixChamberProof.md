# Pulling simultaneous matrix power tests back to the Levi

`LeviCoordinates.matrixChamber` proves `MatrixChamberStatement` by
applying `BlockShape.weightChamber` and `BlockShape.weightRay` to the
coordinates in `WeightMatrices`.

For Galois stability, use `descends` to express the new matrix in terms
of one of the original coordinates. The scalar extension result in
`weightRay` preserves the tests because the embedding fixes the scale.
Block diagonal conjugation preserves them by `weightChamber`. The same
conjugation property gives twisted Levi stability since the geometric
inclusion intertwines twisted conjugations and every Levi element has
block diagonal matrices. For a transporter between two chamber points,
each matrix of the transporter intertwines two matrices passing the power
tests. It is therefore block diagonal. The converse direction of the
Levi detection hypothesis finishes the geometric chamber assertion.

Contraction and diagonal membership follow coordinate by coordinate.
For entry up to conjugacy take a single geometric conjugator \(x\)
putting the point \(p\) into the Levi chamber image. In coordinate \(i\)
put \(D=V_i(p)\), \(h=\rho_i(x)\) and \(X=h^{-1}Dh\). If \(g^{-1}Dg\)
also passes the power tests, then \(h^{-1}g\) intertwines \(X\) and
\(g^{-1}Dg\). Thus \(h^{-1}g\) is block diagonal. For diagonal \(D\),
the equation \(Xh^{-1}=h^{-1}D\) gives the required permutation of the
entries by the assignment result in `weightChamber`.

Finally, apply the compact translation result of `weightRay` to each
matrix image. Finiteness of the family gives a common eventual bound.
The block scalar identity for the maps \(a_k\) identifies the resulting
matrix tests with membership in the chamber at scale \(\pi^k\).

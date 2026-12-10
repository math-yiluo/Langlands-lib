# Fibers of the last row map on the unitary group

For \(m\geq 0\), `unitaryLastRowBlock` embeds \(U(m)\) in \(U(m+1)\) by
\(a\mapsto\operatorname{diag}(a,1)\). Block matrix multiplication proves
multiplicativity and unitarity. The upper-left block recovers \(a\), and the
entries of the block matrix give continuity.

The map `unitaryLastRowSphere` takes a unitary matrix to its last row on the
unit sphere. The fibers are the orbits for left multiplication by the image of
`unitaryLastRowBlock`, as expressed by `unitaryLastRowSphere_eq_iff`.
Left multiplication by \(\operatorname{diag}(a,1)\) preserves the last row.
If \(g,k\in U(m+1)\) have the same last row, the last row of \(x=gk^{-1}\)
is the last row of the identity. In \(xx^*=1\), this makes the last row of
\(x^*\) the same identity row and hence fixes the last column of \(x\).
In block coordinates \(x=\operatorname{diag}(a,1)\), and the upper-left
part of \(xx^*=1\) gives \(aa^*=1\).

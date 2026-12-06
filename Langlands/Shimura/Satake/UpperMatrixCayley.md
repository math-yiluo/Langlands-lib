# Finite Cayley series identities

`upperMatrixCayley` proves the finite Cayley series identities. Each power
in the geometric sum is upper triangular. Multiplication by the initial
strictly upper triangular matrix therefore preserves depth one. Multiplying
the sum by \(1-rX\) gives the identity, which gives
\(F_r(X)(1-rX)=X\).

It follows that \((1+rF_r(X))(1-rX)=1\). The finite geometric sum for
\(-rF_r(X)\) is the inverse of \(1+rF_r(X)\), so it equals \(1-rX\).
This yields \(F_{-r}(F_r(X))=X\). For the perturbation formula, write the
error as \((X-Y)(G(rX)-1)+Y(G(rX)-G(rY))\), where \(G\) is the finite
geometric sum. Each product has depth at least \(d+1\) by the matrix
filtration identities.

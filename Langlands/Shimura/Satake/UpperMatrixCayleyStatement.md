# Finite Cayley series

Let \(F\) be a family of rational algebras and let \(X\) be a family of
strictly upper triangular \(n\)-by-\(n\) matrices over \(F\). For any
rational parameter \(r\), set \(F_r(X)=X\sum_{k=0}^n(rX)^k\).
`UpperMatrixCayleyStatement` says that \(F_r(X)\) is strictly upper
triangular, satisfies \(F_r(X)(1-rX)=X\), and has inverse \(F_{-r}\)
on strictly upper triangular matrices. If the difference \(X-Y\) has depth
\(d\), then \(F_r(X)-F_r(Y)-(X-Y)\) has depth \(d+1\).

The identities come from the finite geometric sum and the filtration by
distance from the diagonal in `UpperMatrixFiltration`. At \(r=1/2\),
the polynomial \(1+F_r(X)\) satisfies the Cayley relation
\((1+F_r(X))(1-rX)=1+rX\). The extra depth of the error controls the
leading entries when these coordinates are used for unipotent multiplication.

# Triangular projection on the unitary Lie algebra

`UnitaryProjectionStatement` gives the algebraic inputs for the ordinary
Whittaker filtration of the quasi-split unitary group. This is a derived
step for the generic packet argument of AGIKMS, Appendix D.1 and D.3,
using the signed antidiagonal realization of Appendix A.3.

Fix the quadratic extension \(E/F\) from a nonsquare \(a\) in characteristic
zero and work in size \(n+1\). The Lie algebra \(Y\) consists exactly of
the matrices carried to their negatives by the signed adjoint. Let
\(\beta\) be the half-trace pairing scaled by \(c\in F^\times\).
The sum \(x\) of the negative simple matrices is the shift with ones
immediately below the diagonal. It belongs to \(Y\), is nilpotent,
and \(x^n\ne0\). The matrix bracket, \(d=[x,-]\), and strict upper
projection \(q\) restrict to \(Y\), with \(q^2=q\). The functional at \(x\)
is
\[
  \beta(x,y)=\frac{c}{2}\operatorname{Tr}_{E/F}
    \left(\sum_{j=0}^{n-1}y_{j,j+1}\right).
\]

The form \(\beta(dm,y)=\beta(x,[m,y])\) is skew and pairs \(qm\)
with \(y\) as it pairs \(m\) with \(y-qy\). The projection kills
\(\ker d\), and the functional at \(x\) vanishes on \(\ker q\).

# Separating the ambient central characters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.3.3, p. 1161, formula (1) and the following remark, remove the terms for
the ambient twisted space by testing against cuspidal functions. This is a
conditional reduction of that argument over a nonarchimedean local field
of characteristic zero. It allows several central characters in the same
comparison.

Write \(U\) for the given set of Schwartz–Bruhat tests and \(B_i\) for a
finite block of virtual tempered traces with common central character
\(\chi_i\). With the height coordinates \(e\), let \(v_{ip}(s)\) be the sum
of the twisted trace distributions with the coefficients of row \(p\) of
\(B_i\). For probability Haar measure on the imaginary twist torus put
\[
 D_i(f,g)=\int\sum_{p,q} a^i_{pq}
     \overline{v_{ip}(s)(f)}\,v_{iq}(s)(g)\,d\sigma(s).
\]
`term` is \(D_i\) and `total` is the sum over \(i\). Only finitely many
integrated terms may be nonzero for each pair in \(U\). There is no uniform
bound on the indices in that hypothesis.

`Statement` assumes a full lattice, the height and period results
`CentreHeights.Statement` and `CentralPeriods.Statement`, and the two
single-block results `EllipticMatrix.Statement` and `EllipticAverage.Statement`.
It requires the following conditions.

* The tests in \(U\) are cuspidal for the displayed Levi family and closed
  under left translation by the fixed split centre. The invariant and
  endoscopic orbital terms agree there on the ambient pieces.
* Distinct indices give characters distinguished by some element of
  height zero. For each block the traces at zero are independent on \(U\).
  Every twist trivial on central heights sends each of its basis traces
  into their span at zero, as distributions on all tests.
* On \(U\times U\), the sum of the \(D_i\) equals
  `EllipticPairing.Family.left` plus `right`, evaluated on the invariant
  classes. This is the geometric comparison after the proper terms have
  disappeared on cuspidal pairs.

For each block there are matrices realizing the twists for every parameter,
and every entry of the coefficient matrix averaged over the finite period
group is zero. Every \(D_i\) and their sum vanish on **all** test pairs.
The coefficient conclusion uses the averaged representative, since a
change of variable by a period preserves the integrated pairing. Construction
of the spectral expansion and verification of the basis hypotheses remain
separate inputs.

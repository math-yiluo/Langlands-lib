# Averaging the elliptic matrix over twists fixing a central character

`EllipticAverage.Statement` gives a period-invariant presentation for
the finite ambient block in Mœglin–Waldspurger II, X.3.3, p. 1161,
formula (1) and the following remark. The average is a derived way of
handling the choice of central character modulo imaginary twists.

Use the setting of `EllipticMatrix` over a nonarchimedean local field
of characteristic zero, with a source space, a triplet and a family
of elliptic representatives. The height coordinates identify the
ambient height group with a full lattice. In some real basis the
heights of the fixed split centre are exactly the lattice elements with
integral coordinates. Use additive Haar probability on the ambient
twist torus. The block has finitely many virtual tempered traces
\(T_i(s,f)\), all with the same unitary scalar action of the fixed
split centre before twisting. As in `EllipticMatrix`, write
\[
 P_a(f,g;s)=\sum_{i,j} a_{ij}\overline{T_i(s,f)}T_j(s,g).
\]

`Twists` gives the finite subgroup \(K\) of twists trivial on all
central heights and matrices \(m(k)\) satisfying
\(T_p(k+s,f)=\sum_i m(k)_{pi}T_i(s,f)\) on every test. Define
\[
 a'_{ij}=|K|^{-1}\sum_{k\in K}\sum_{p,q}
 a_{pq}\overline{m(k)_{pi}}m(k)_{qj}.
\]
Assuming `EllipticMatrix.Statement`, the conclusions are as follows.

* The new integrand is the mean of \(P_a(f,g;k+s)\) over \(K\).
  It is invariant under \(K\) and has the same integral as the original
  integrand for all compact locally constant tests \(f,g\).
* Suppose \(U\) consists of tests whose classes are cuspidal for the
  listed Levis and is closed under left translation by the fixed split
  centre. On \(U\) assume agreement of the two weighted orbital values
  at every listed representative for the isomorphism terms, and linear
  independence of the untwisted virtual traces. Suppose the integral
  of \(P_a\) agrees on \(U\times U\) with the sum of the two terms of
  `EllipticPairing`, in the geometric normalization of X.3.2, p. 1154.
  Then every entry of \(a'\) is zero and the integral of \(P_a\) is
  zero on **all** pairs of tests.

The conclusion about individual entries concerns the averaged matrix.
The original presentation can have nonzero entries invisible to the
integrated pairing.

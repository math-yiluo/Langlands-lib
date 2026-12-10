# Left multiplication on the upper block coordinates

Let \(P=LU\) be a standard block parabolic subgroup of
\(\mathrm{GL}_n(F)\) over a nonarchimedean local field. Write
\(u=1+X\) with upper blocks \(X_{ij}\), and write \(n_i\) for the size
of block \(i\). For \(\ell\in L\), `radicalLeftScale` sends \(u\) to the
radical element with coordinates \(\ell_i X_{ij}\).

`map_radicalLeftScale` proves that this map pushes forward every Haar
measure on \(U\) to that measure multiplied by

\[
  \left(\prod_{i<j}|\det\ell_i|_F^{n_j}\right)^{-1}.
\]

The proof transports the product of rectangular additive Haar measures
to \(U\) using its upper block coordinates. Rectangular Haar scaling
gives the determinant factor separately for each pair \((i,j)\), and
the product measure gives the displayed factor. Haar uniqueness extends
the identity to the supplied measure.

This is the change of variables from \(\ell(1+X)\) to \(\ell+\ell X\)
in the \(p\)-adic setting of Waldspurger's *Sur les intégrales orbitales
tordues pour les groupes linéaires: un lemme fondamental*, Canadian Journal
of Mathematics 43 (4) (1991), 852–896, Lemma IV.4, pp. 865–866.

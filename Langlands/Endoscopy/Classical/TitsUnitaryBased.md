# Rational transporters for unitary Levis and Borel pairs

`Langlands.Endoscopy.ClassicalTits.Unitary.ClassificationStatement` specializes
`Frame.WeylRange` of `TitsBased` to each pair of standard parabolics in a
quasi-split unitary group over a p-adic field $F$ with quadratic extension $E$.
It is the matrix formulation of the two transporter descriptions in
AGIKMS §1.7, pp. 23–24. The triangular and diagonal tests use matrices over
$E$ in the signed antidiagonal basis of A.3, pp. 140–142.

The statement requires a unique parameter $a$ for the factorization $g=N(a)m$
of a rational Levi transporter with $m$ in the source Levi. It also requires
the analogous characterization of transporters of Borel pairs with $m$
diagonal, and that each based relative $a$ have the prescribed rational
representative carrying the pairs. Here $a$ is the absolute permutation of
the entire diagonal torus in `TitsUnitary`. Its compatibility with negative
reversal implements descent. The whole group in the frame is connected in
the algebraic sense, so the Levi and its connected component coincide.

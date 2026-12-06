# Diagonal circle weights of the Harris tangent representation

The compact Lie algebra of the norm-one pair consists of the matrices
whose distinguished component commutes with the signature matrix
\(J=\operatorname{diag}(1,\ldots,1,-1)\). Commutation with \(J\) is
equivalent to vanishing of the off-block column and row. Every choice
of these entries is realized by a matrix supported at the distinguished
place. Thus `harrisUnitaryTangentCoordinates` identifies the tangent
quotient with two copies of \(\mathbb C^{n-1}\).

For integer exponents \(c_j\), `harrisUnitaryCompactCircle` puts
\(\operatorname{diag}(z^{c_1},\ldots,z^{c_n})\) at the distinguished
place and the identity at every other place. The diagonal matrix is
unitary and commutes with the image of the Harris domain homomorphism.
Conjugation scales entry \(ab\) by \(z^{c_a-c_b}\). In the coordinate
basis, the column entries have weights \(c_j-c_n\), and the row entries
have weights \(c_n-c_j\), for \(j<n\).

If the \(c_j\) are distinct, exactly one weight in each pair is positive.
The exterior-power weight calculation gives a one-dimensional space
at the sum of the positive weights in degree \(n-1\), and dimension
zero there in every other degree.
`harrisUnitaryTangentExterior_weightSpace_eq_bot` shows that every
exterior degree has zero weight space above this bound.

This specializes the exterior weight comparison of Borel and Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed., II.5.3, printed p. 41, to the signature
\((n-1,1)\) tangent representation and evaluates it on a diagonal circle.

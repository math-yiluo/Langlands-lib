# Adjoint characteristic coefficients on a split abelian fixed space

For a finite-dimensional Lie algebra over a field, the linear family
\(x \mapsto \operatorname{ad}(x)\) has a characteristic polynomial whose
coefficients are multivariate polynomials in the coordinates of \(x\).
`adjointCharacteristicCoefficient` takes one coefficient of this
polynomial. The coefficient of \(T^i\) is homogeneous of degree
\(\dim L-i\) for \(i \leq \dim L\). A Lie automorphism intertwines the
adjoint maps for \(x\) and its image, so their characteristic coefficients
agree. The coefficients below the leading term vanish together exactly
when the adjoint map is nilpotent, by Cayley–Hamilton.

Suppose in addition that the field has characteristic zero, the solvable
radical is central, and the fixed space of a Lie automorphism \(e\) is
abelian and complementary to \(\operatorname{im}(e-1)\). Let \(x\) be in
that fixed space with nilpotent adjoint. For any other fixed vector \(y\),
the product of their adjoints is nilpotent because the two maps commute.
Its trace vanishes, so the Killing form pairs \(x\) to zero with every
fixed vector. Invariance of that form under \(e\) gives zero pairing with
\(\operatorname{im}(e-1)\) as well. The Killing radical lies in the solvable
radical, so \(x\) belongs to the center.

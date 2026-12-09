# Square degree of a polarization

`DualWitness.exists_pos_hasDegreeSquare` gives a positive square degree for an
actual polarization of specified relative dimension over a connected locally
Noetherian scheme with an algebraically closed geometric point. The residue
characteristic is arbitrary. `DualWitness.degreeIndex` is the positive square
root of this degree, with positivity and the constant rank formula given by
`DualWitness.degreeIndex_spec`.

On the geometric fiber the diagonal Poincaré line bundle is ample, and its
Mumford map is twice the polarization. The Mumford Euler characteristic
formula computes the degree of this doubled map as a square. The symmetric
multiplication formula gives the degree \(2^{2g}\) of multiplication by two
in relative dimension \(g\). Multiplicativity of finite flat rank shows that
the Euler characteristic is divisible by \(2^g\) and that the degree of the
polarization is the square of the quotient. Surjectivity gives positivity.
The Cartesian square for base change computes the original rank at the
chosen geometric point, and local constancy extends the degree to the whole
connected base.

This is the degree calculation for the polarization in the ordinary moduli
description of Lan, *Arithmetic Compactifications of PEL-Type Shimura
Varieties* (2008), Proposition 1.4.3.3. The proof uses the diagonal Poincaré
construction and the geometric-fiber Mumford degree theorem.

# Scalar Levi pairings of covering constant terms

`CoverLeviConstantTermPairingStatement` concerns a radical of a parabolic with
connected reductive Levi over a number field and a finite central covering with
compatible rational and radical lifts. It uses a continuous, rational-invariant
test on the induced Levi covering. The test must decay rapidly on a set meeting
all rational orbits in the norm-one group, for the height of the positive-size
matrix representation restricted to the Levi.

At each fixed right translate, pairing the radical constant term with this test
on the norm-one Levi quotient defines a continuous complex-linear functional
on the ambient uniform-growth Fréchet space at any nonnegative exponent.
The integrand is absolutely integrable for every vector in that space.

The constant term preserves the height bound uniformly in the vector. Restriction
to the Levi and right translation changes only its bound coefficient. The norm-one
estimate bounds the pairing by a multiple of the order-zero weighted derivative
seminorm. Point evaluation of the constant term gives linearity under the quotient
integral, and the seminorm bound gives continuity. These functionals give the
scalar evaluations used for covering cuspidal tests.

`coverLeviConstantTermPairing_anyExponent` gives the same functional for
every real growth exponent \(R\). It bounds the source norm to the
power \(R\) by a fixed multiple of the submultiplicative height to the
power \(\max(R,0)\), and uses that nonnegative height power throughout
the quotient integral estimate.

[Bernstein–Lapid, §6.2, (6.7)–(6.8), and §8.4, (8.2b)](https://doi.org/10.1090/jams/1020)

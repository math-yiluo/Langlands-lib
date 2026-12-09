# Banach-valued division by a holomorphic clearing factor

`affineLineCircleQuotient` averages the numerator scaled by the reciprocal
of the denominator on an affine complex circle. The numerator takes values
in a complex normed space.

`exists_eqOn_affineLineCircleQuotient` works with a complex Banach space, a
locally compact complex parameter space, and separating continuous linear
functionals on the Banach space. Suppose the tests of a family are holomorphic
and multiplication by a scalar holomorphic factor gives a continuous family.
Near a parameter where the factor has a nonzero germ, the original family
equals the circle quotient of the cleared family on a neighborhood.

The proof uses `exists_open_division_circle` to choose a family of parallel
closed discs contained in the domain, with the factor nonzero on their
boundaries. On the boundary the quotient is continuous and equals the
original family. Each scalar test satisfies the Cauchy mean value formula.
`AffineLineCircleAverage` uses these identities and separation to recover
the vector value from a continuous boundary average.

`continuousOn_of_holomorphic_smul` applies the result on an open subset of
a connected open domain of the clearing factor. Holomorphic uniqueness on
the larger domain ensures a nonzero germ at each point of the subset.

# Cartan comparison with prescribed parameters

`CoverSphericalModel.normalizedCartanSum` multiplies the Cartan sum by the model Cartan factor and uses the product of the supplied lattice character and the lattice modulus as its spherical parameter.

`CoverSphericalModel.normalized_cartanSum_eq` compares two spherical models satisfying the simple reflection recursion. They use the same uniformizer, the first has degree one, and the second has compact open integral image. For each lattice character compatible with both central values, use the product of that character with the respective lattice modulus as the parameter in each model. The two Cartan sums multiplied by their respective Cartan factors agree for every dominant exponent tuple with last entry zero.

This is the fixed-parameter consequence of `CoverSphericalModel.permAverage_eq_of_recursion`. The modulus is one at the constant cocharacter. For a common normal subgroup inside the second Cartan stabilizer, `cartanStabilizer_le` places it inside the first stabilizer too. The recursion gives equality on permutation representatives at the given lattice character. `eigenvalue_eq_of_perm` then gives equality of the normalized eigenvalues, which `sphericalEigenvalue_normalizedCartanFunction` expresses as the required products.

`kpTame_cartanSum_eq` specializes this argument to the linear and tame covering models using `linear_recursion` and `kpCover_recursion`. Dividing by the nonzero linear half modulus gives the ratio of half moduli used in the covering standard tests. The hypotheses on the two central values are phrased for the tuple character and the covering parameter of `IsKPTameTupleSeries.scalarValue_eq_sphericalVector`, respectively.

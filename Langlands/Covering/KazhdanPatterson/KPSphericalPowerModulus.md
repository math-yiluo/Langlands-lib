# The half modulus on the power lattice

The character `kpLatticeCharacter` of the exponent lattice attached to a
tuple $z$ has value $\prod_i z_i^{b_i}$ at $b$. This module identifies the
normalization needed to use that character in a `CoverSphericalModel` for
an induced representation.

* `kpTorusHalfModulus_eq_diagonal` equates the positive half modulus used in
  genuine induction above a diagonal matrix with `kpDiagonalHalfModulus` of
  its diagonal entries. The torus modulus is the product over positive
  roots by `kpTorusModulus_eq` and `coe_upperRootProduct_one`. Taking the
  square root through the products gives the desired expression.
* `CoverSphericalModel.latticeModulus_eq_diagonal` identifies the model's
  lattice modulus at any exponent vector $b$ with the diagonal half modulus
  at the $n$-th power of the uniformizer diagonal. The uniformizer has
  additive order one. As in the dominant calculation of `KPSphericalParameter`,
  squaring reduces the comparison to summing $b_i-b_j$ over $i<j$. Keeping
  the exponent integral gives the identity on the whole lattice.
* `KPPrincipalSeriesCharacter.scalarValue_lattice_mul` applies these two
  formulas to the scalar value of any vector in the genuine principal
  series. Assume the model has degree $n$, its lattice map is
  `kpSphericalTorus`, and the central character on those powers is
  `kpLatticeCharacter z`. Left multiplication by a lattice element then
  multiplies the scalar value by the product of `kpLatticeCharacter z` and
  the model's lattice modulus. Indeed the power section is central in the
  covered torus, so the scalar covariance law of `KPScalarIntertwiner`
  applies to this element of the inducing subgroup.

# Witt lattice indices and determinant orders

For a linear map $\varphi:M\to N$ over the Witt vectors $W=W(k)$ of a perfect
field of characteristic $p$, `wittIndex` is the length of the cokernel as an
integer, with infinite length assigned zero. The purpose is to evaluate the
orders of rational determinants arising from integral Dieudonné modules.

* `wittOrder_integral` identifies the normalized Witt order of a nonzero integral
  element with the integer obtained from `Ring.ord`. Both give the exponent of
  $p$ in the expression of the element as a unit times a power of $p$.
* `wittOrder_det_eq_index` gives the order of the determinant of a finite free
  endomorphism with nonzero determinant as `wittIndex`.
* `wittOrder_matrix_eq_index` gives nonvanishing and the same formula for an
  injective map with source and target bases on a common finite index set.
  Precomposition with the basis identification leaves the image unchanged.

The underlying calculation over a principal ideal domain adapts the Smith
normal form argument of `Langlands.Algebra.PadicLatticeIndex`. For an injective
endomorphism, identify its range with the source using the adapted bases.
This changes the determinant by a unit and makes it the product of the nonzero
Smith coefficients. The quotient decomposes into the product of the cyclic
quotients by those coefficients. Additivity of length on the product and of
`Ring.ord` on multiplication yield the equality. In the determinant formulation,
injectivity follows by applying the matrix in any basis to coordinate vectors.

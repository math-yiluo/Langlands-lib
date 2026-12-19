# Adjoint coordinates from the model Lie lattice

These lemmas compare coordinate integrality with the intrinsic Lie lattice
in `Langlands.Endoscopy.Weighted.HyperspecialExponential`.

`IntegralExponential.exists_coordinates` chooses finite coordinates on the
generic Lie algebra such that the hyperspecial lattice consists of the
vectors with integral coordinates. Smoothness of the reductive model makes
its Lie lattice a full lattice by `IntegralModel.lieLattice_isLattice`.
An integral basis extends to a field basis, with the same vectors. The
basis expansion in either direction shows that lattice membership is
equivalent to integrality of all coefficients. `Lie.finiteCoordinatesOfBasis`
gives coordinates on all test algebras. The scalar extension formula on
\(1\otimes x\) identifies the base-field coordinates with those of the
chosen basis.

For a matrix representing an action in these coordinates, integrality
of its entries is equivalent to preservation of the lattice. One direction
uses the formula for matrix multiplication on a vector. The other tests
the standard basis vectors.

* `integral_adjoint_of_mem` applies this observation to rational points of
  the adjoint representation. The affine and rational matrix formulas agree
  over the base test, and `IntegralModel.adjoint_mem_lieLattice` gives
  preservation by every integral point.
* `integral_differential_iff` applies it to the differential of this
  representation. `Lie.adjointDifferentialLieHom_apply_bracket` identifies
  the represented operation with the Lie bracket.

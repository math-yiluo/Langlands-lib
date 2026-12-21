# Scalar split directions for the classical families

These specializations of `FormLie.scalar` establish `FlagPair.HasScalarSplit`
for classical matrix flags. Together with `FlagPair.mem_levi_iff_of_scalar`
they give the group Levi identification for the block data of AGIKMS
§§1.1–1.3 in the cases below. `IsResidualPlane` means that exactly two
coordinates have label zero.

* In `bc_signs` the symplectic Gram coefficients change sign on reversal
  and the odd orthogonal coefficients are constant. Reversal fixes at most
  one index. In `bc_scalar` the symplectic plane test therefore uses the
  coefficient one with opposite signs. In odd dimension the fixed middle
  axis has label zero and cannot be in a pair of distinct exchanged axes,
  so those axes cannot be the only two zeros.
* In `unitary_signs` conjugation fixes the signs. The sum of an index
  and its reverse is the dimension minus one, which gives the common
  ratio of the signs. In `unitary_scalar` unequal signs permit coefficient
  one. For equal signs the coefficient \(\mathrm i\) works because
  conjugation negates it.
* `orthogonal_scalar` and `special_scalar` apply to the normalized even
  orthogonal groups. The Gram coefficients are one. In the nonsplit real
  case conjugation on the coefficient field is trivial and a fixed middle
  axis rules out an isolated exchanged pair of zeros. In the split case
  the hypothesis excludes `IsResidualPlane`. These two results make no
  assertion about a split residual plane.
* `glReal_scalar` and `glComplex_scalar` specialize `scalar_linear` using
  the identity map into the matrix units group.

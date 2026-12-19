# Uniformizers and the reduction of model tangents

Let an affine integral model over a discrete valuation ring be smooth, and fix
an irreducible element $\pi$. This module supplies two division arguments for
the Lie lattice, derived from the Library's generic and special fibre results.

* `exists_pow_mem` expresses a generic tangent using the base change of the
  smooth Lie module. For a simple tensor, write the scalar as a fraction and
  replace its denominator by an associated power of $\pi$. For a sum, multiply
  the two clearing powers.
* `nonunit_vanishes` records that a nonunit maps to zero in the algebraic
  closure of the residue field.
* `divisible_of_matrix_zero` assumes the matrix of a model tangent vanishes in
  that closure for a representation monomorphic on underlying schemes. First
  descend the equality to the residue field. Naturality and injectivity of the
  tangent matrix then show that the vector is in the kernel of Lie reduction.
  This kernel is the maximal ideal times the Lie module. Since $\pi$ generates
  that ideal, the vector is $\pi$ times a model tangent.

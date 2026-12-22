# Rational points of the even special orthogonal scheme

For any topological field $F$ of characteristic zero with continuous
ring operations, `EvenOrthogonal.MatrixModel.equiv m d` is a multiplicative
homeomorphism from the rational points of `scheme m d` with their scheme
point topology to `points m d` with the subgroup topology. It works for
every square class of $d$ and every $m\geq 0$, so includes the even special
orthogonal matrix groups of AGIKMS, §§1.1–1.2, Appendix A.3 and Appendix C.1,
over dyadic fields as well.

`mem_range` specializes `matrix_range` at the identity test of $\mathrm{Spec}(F)$.
The canonical global sections isomorphism carries the scalar extension of
the Gram matrix back to the Gram matrix, commutes with matrix products and
transpose, and transports the determinant equation. This gives precisely the
membership test for `points`. Apply `rationalPointSubgroupHomeomorph` to the
closed embedding and restrict the general linear point homeomorphism to
this subgroup. `equiv_val` records the resulting matrix map.

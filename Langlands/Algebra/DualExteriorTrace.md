# The trace of an induced map on an exterior algebra

This module, namespace `Langlands.CliffordWigner`, computes the trace of the algebra
endomorphism \(\Lambda f\) of an exterior algebra induced by a linear map \(f\), and from it the
supertrace on \(\Lambda L^*\) used for Lefschetz-type numbers.

## Principal minors

`det_one_add_eq_sum_minors`: for a square matrix \(M\) over a commutative ring,
\[
\det(1+M)=\sum_{S}\det M_{SS},
\]
the sum over all subsets \(S\) of the index set of the principal minors. The determinant is
the alternating row map `Matrix.detRowAlternating`; expanding it multilinearly in the rows
\(M_i+1_i\) (`AlternatingMap.map_add_univ`) gives one term for each set \(S\) of rows taken from
\(M\), and Mathlib's `Matrix.det_piecewise_one_eq_submatrix_det` identifies that term with the
principal minor on \(S\).

## The trace of \(\Lambda f\)

Let \(V\) be a complex vector space with a basis \(b\) indexed by a linearly ordered type
\(I\). Mathlib's `Module.Basis.ExteriorAlgebra` is the basis of \(\Lambda V\) indexed by the
finite subsets \(S\) of \(I\).

- `basis_exteriorAlgebra_apply`: its vector at \(S=\{s_0<\dots<s_{q-1}\}\) is
  \(b_{s_0}\wedge\dots\wedge b_{s_{q-1}}\).
- `basis_exteriorAlgebra_repr_ιMulti`: the coefficient at \(S\) of
  \(v_0\wedge\dots\wedge v_{q-1}\) (\(q=|S|\)) is \(\det\big(b^{s_j}(v_i)\big)_{i,j}\); this
  unfolds the basis through the graded pieces \(\Lambda^qV\) and Mathlib's
  `exteriorPower.ιMultiDual_apply_ιMulti`.
- `basis_exteriorAlgebra_repr_map_self`: for \(I\) finite, the diagonal coefficient of
  \(\Lambda f\) at \(S\) is the principal minor on \(S\) of the matrix of \(f\) (a transpose and
  an order-preserving reindexing of the determinant above).
- `trace_exteriorAlgebra_map`: \(\operatorname{tr}\Lambda f=\det(1+[f]_b)\), the trace being
  the sum of the diagonal coefficients and `det_one_add_eq_sum_minors` the sum of the
  principal minors. `trace_exteriorAlgebra_map'` is the basis-free form
  \(\operatorname{tr}\Lambda f=\det(1+f)\) for finite-dimensional \(V\).

## Supertrace on \(\Lambda L^*\)

For a finite-dimensional complex vector space \(L\), with `transposeMap` and `gradeInv` of
`Langlands.Algebra.DualExteriorCAR`:

- `trace_transposeMap`: \(\operatorname{tr}\Lambda(f^*)=\det(1+f)\), since the transpose of
  \(1+f\) has the same determinant (`LinearMap.det_dualMap`).
- `trace_gradeInv_mul_transposeMap`: for linear maps \(Q,h\) of \(L\),
  \[
  \operatorname{tr}\big(\gamma\,\Lambda(Q^*)\,\Lambda(h^*)\big)=\det(1-hQ),
  \]
  where \(\gamma\) is the grade involution. Since \(\gamma=\Lambda((-1)^*)\) and
  \(\Lambda(h_1^*)\Lambda(h_2^*)=\Lambda((h_2h_1)^*)\), the operator is \(\Lambda((-hQ)^*)\).

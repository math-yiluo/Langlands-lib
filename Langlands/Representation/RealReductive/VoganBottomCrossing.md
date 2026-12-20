# A bottom weight estimate across compact root walls

For two real lists of simultaneous adjoint degrees $d,f$ define
$$
C(d,f)=\tfrac12\sum_{d_i f_i<0}|f_i|.
$$
`crossingSum_eq` expresses this as the half sum of positive parts of $f$
minus the same sum on the zero part of $d$ and minus half the trace of
$f$ on the positive part of $d$. The proof compares the contributions
index by index. Extending both lists by more entries can only increase
this sum (`crossingSum_inl_le`).

`bottom_strict_crossing` is an internal extension of the strict estimate
for aligned conjugates in `VoganBottomSeparation`. Write $D$ for the
compact grading point and $X$ for a different compact conjugate lying
with $D$ in a compact flag. For a fine label, the real part of each
Levi eigenvalue at a lift of $X$, twisted by the transfer determinant,
is strictly less than the real part of the bottom value plus $C(d,f)$,
where the two lists are the compact adjoint degrees of $D$ and $X$.

The flag supplies compatible joint bases on the compact and ambient
algebras by `paired_grades`. Apply `bottom_bound` on the zero part of
the original grading, and account for the transfer by `twistedScalar_re`.
Conjugacy preserves each total half sum. The resulting adjustment is
twice the compact crossing sum minus the ambient one, hence at most the
compact crossing sum. Strictness follows from the trace pairing of the
two distinct conjugate grading points.

# The exterior derivative on linear vector fields

Let \(T_0,\dots,T_q\) be continuous linear maps \(E\to E\), viewed as vector fields
\(y\mapsto T_k y\), and let \(\omega\) be a form differentiable at \(x\).
`extDeriv_apply_linearVectorField` evaluates \(d\omega(x)(T_0x,\dots,T_qx)\) as
\[
\sum_j (-1)^j\, D\bigl(y\mapsto \omega(y)(T_0y,\dots,\widehat{T_jy},\dots)\bigr)(x)(T_jx)
+\sum_j\sum_{i<j}(-1)^j\,\omega(x)(T_0x,\dots,T_{i-1}x,[T_i,T_j](x),T_{i+1}x,\dots,\widehat{T_jx},\dots),
\]
where the Lie bracket of the linear vector fields is \([T_i,T_j](x)=T_j(T_ix)-T_i(T_jx)\).
The two sums are indexed exactly as in the Library's Chevalley–Eilenberg differential
`Langlands.Archimedean.chevalleyEilenbergDifferential`, so that an invariant form can be
compared term by term with a Lie algebra cochain.

The proof applies Mathlib's formula for the exterior derivative on vector fields,
`extDeriv_apply_vectorField`, whose bracket terms are indexed by pairs \((i,j+1)\) with
\(i\le j\), and converts them with `sum_update_removeNth_eq_neg_sum_vecCons` from
`Langlands.LinearAlgebra.AlternatingBracketSum`. The Lie bracket of the linear vector fields is
computed by `VectorField.lieBracket_eq`. In degree zero there are no bracket terms, and the
statement follows from `extDeriv_apply_vectorField_of_pairwise_commute`.

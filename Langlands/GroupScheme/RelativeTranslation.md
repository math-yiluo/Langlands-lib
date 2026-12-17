# Translation by a point over another base

Let \(G\) act on the left on \(X\) over \(S\). For \(f:T\to S\) and
\(p\in G(T)\), `SchemeAction.relativeTranslation` defines a
\(T\)-automorphism \(t_p\) of \(X_T=X\times_S T\). The motivating
case in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 8.1.6, takes \(T\) to be the geometric point of the base
field. No rationality of \(p\) over \(S\) is necessary.

For a test \(Y\to T\), a \(T\)-map \(Y\to X_T\) corresponds to an
\(S\)-map \(x:Y\to X\). Under this adjunction the action of \(t_p\) is
\(x\mapsto p|_Y\cdot x\), where `parameter f Y` is the structural map
to \(T\) viewed over \(S\). The definition uses this formula on the
identity of \(X_T\). Naturality of the adjunction and of the action
then proves `relativeTranslation_apply` on every test.

Applying this description twice and using the left action law gives
\(t_q\circ t_p=t_{qp}\) in `relativeTranslation_comp`. The unit acts
as the identity by `relativeTranslation_one`. Substituting the inverse
point on either side proves that \(t_{p^{-1}}\) inverts \(t_p\),
both in the slice and on underlying schemes.

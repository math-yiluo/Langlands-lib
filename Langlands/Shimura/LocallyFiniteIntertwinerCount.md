# Counting intertwiners into a locally finite direct sum

Let \(k\) be a field, let \(X\) and \(M\) be \(k\)-vector spaces with families
of operators \(x_i\) and \(m_i\) indexed by the same type \(I\), and let \(M\)
be the locally finite direct sum (`LocallyFiniteDecomposition`, from
`Langlands.Shimura.LevelHeckeHomLocallyFinite`) of spaces \(N_t\) carrying
operators \(n_{t,i}\), the inclusions \(N_t\to M\) intertwining \(n_{t,i}\)
with \(m_i\). If every intertwiner \(X\to N_t\) is a multiple of one
intertwiner \(\varphi_t\), and \(\varphi_t\ne 0\) exactly for the \(t\) in a
finite set \(S\), then the space of intertwiners \(X\to M\) has dimension
\(|S|\).

This is the linear-algebra core of counting multiplicities in a direct sum of
irreducible representations by Schur's lemma; the operator families allow it
to be applied to \((\mathfrak g, K)\)-modules, where the relevant operators are
the action of a compact group together with that of a Lie algebra. The
result is derived here, not taken from a source.

## Statements

In the namespace `Langlands.Shimura.LevelHecke`:

* `mem_operatorIntertwiners_iff_comp`: \(f\) lies in
  `Langlands.operatorIntertwiners x m` if and only if
  \(f\circ x_i = m_i\circ f\) for every \(i\).
* `LocallyFiniteDecomposition.congr d e`: the decomposition of \(Y'\) obtained
  from a decomposition `d` of \(Y\) and a linear equivalence
  \(e : Y\simeq Y'\), with inclusions \(e\circ i_t\) and projections
  \(p_t\circ e^{-1}\) (`congr_inclusion`).
* `LocallyFiniteDecomposition.finrank_operatorIntertwiners_eq_card d x m n hd φ hφ hspan S hS`:
  the count above, `Module.finrank k (operatorIntertwiners x m) = S.card`,
  with `hd : ∀ t i, d.inclusion t ∘ₗ n t i = m i ∘ₗ d.inclusion t`,
  `hφ` saying \(\varphi_t\) is an intertwiner, `hspan` that every intertwiner
  \(X\to N_t\) is a multiple of \(\varphi_t\), and
  `hS : ∀ t, t ∈ S ↔ φ t ≠ 0`.
* `directSumSingleEquiv i₀ h`: if every summand \(\beta_i\), \(i\ne i_0\),
  of a direct sum is zero (subsingleton), the inclusion of \(\beta_{i_0}\) is
  a linear equivalence onto \(\bigoplus_i\beta_i\) (`directSumSingleEquiv_apply`).

## Proof of the count

The linear map \(L : k^S\to\operatorname{Hom}_{x,m}(X, M)\),
\(c\mapsto\sum_{t\in S} c_t\, i_t\varphi_t\), takes values in the
intertwiners because the inclusions intertwine. Composing with the projection
\(p_t\) gives \(p_t\circ L(c) = c_t\varphi_t\) (from \(p_t i_t = 1\) and
\(p_t i_s = 0\) for \(s\ne t\)), so \(L\) is injective since
\(\varphi_t\ne 0\) for \(t\in S\). For surjectivity, an intertwiner
\(f : X\to M\) has intertwining components \(p_t\circ f\)
(`projection_comp_of_inclusion_comp`), so \(p_t\circ f = c_t\varphi_t\), which
vanishes for \(t\notin S\); the locally finite sum formula
\(y = \sum_t i_t p_t y\) then gives \(f = L(c)\). Hence
\(\dim\operatorname{Hom}_{x,m}(X,M) = \dim k^S = |S|\).

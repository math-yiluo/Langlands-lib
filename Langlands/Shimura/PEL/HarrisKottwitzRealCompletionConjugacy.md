# Harris conjugacy over the real completions

For the totally real field \(E\) of the Harris data, `realCompletionEquiv`
identifies \(\mathbf R\otimes_{\mathbf Q} A\) with
\(\prod_{v\mid\infty} E_v\otimes_E A\). This is the Library's real-embedding
algebra splitting. The map from real embeddings to places reindexes the
product, and the canonical isomorphism \(E_v\simeq\mathbf R\) identifies each
completion factor with its real-embedding factor. Evaluation sends \(r\otimes a\)
to the tensor of the image of \(r\) in \(E_v\) with \(a\).
[Real algebra splitting](../../Global/RealAlgebraSplitting.md)

The tensor formula shows that the equivalence intertwines the rationally
extended involution with the placewise involutions. The map `realCompletionUnit`
projects an underlying unit to one factor. A real unit is unitary exactly when
all of its projections are unitary.

Stable real conjugacy implies conjugacy of the underlying units in each
completion factor by the complex matrix charts. Ordinary real conjugacy gives
a conjugator with absolute multiplier one using the central scalar
normalization. Under the Harris rank alternative the multiplier is positive,
so this conjugator is unitary and projects to a unitary conjugator at every
real place. Conversely, for two points with the same multiplier, a family of
unitary conjugators combines into one real unitary conjugator through
`realCompletionEquiv`.

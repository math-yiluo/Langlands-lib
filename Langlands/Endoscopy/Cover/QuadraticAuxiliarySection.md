# The χ-section inside the elliptic auxiliary L-group

Let $E=F[\sqrt d]$ with $d$ nonsquare over a nontrivially normed field.
Use the extension $W_u$ of `EndoscopicSL2Weil` with odd lift squaring to
$u\in F^\times$. The calculation works for every $u$. Let $\chi$ be a
continuous character of $E^\times$ satisfying `IsChi` and $r$ a continuous
auxiliary cocycle. This specializes the comparison of embeddings in
Langlands and Shelstad, *On the definition of transfer factors*, §§2.5–2.6
and 3.5, to the matrix model for the positive root $2$.

`relativeChiSection` is the graph of `relativeChiMatrix` over $W_u$. The
factorization into a torus element and the Weyl representative proves
membership in the endoscopic extension. Multiplicativity and continuity
follow from the two projections. Composing with the closed embedding of
`QuadraticAuxiliaryKernel` gives `auxiliaryChiSection`. Its projection back
to $W_u$ is the identity. Write $\eta$ for `auxiliaryCharacter hr` and
$\widehat h(z)=(z,z^{-1})$ for `dualHilbert`. On the subgroup $E^\times$
the induced dual torus component is

$$
 \widehat h(\chi(y)^2)\,(\eta(y),\eta(\bar y)).
$$

This follows from `auxiliaryEmbedding_spec`, the quadratic χ-cochain
formula and `auxiliaryCharacter_unit`. Thus the inverse of its first
coordinate is a continuous character `auxiliaryThirdTwo`. Applying
`auxiliaryCharacter_thirdTwo` gives its value

$$
 \chi(y/\bar y)^{-1}\eta(y)^{-1}.
$$

On scalars this reduces to $\eta^{-1}$ because the Hilbert map kills
$F^\times$. For fixed $\chi$ two such characters coincide exactly when
their auxiliary characters coincide, by cancellation at each $y$.

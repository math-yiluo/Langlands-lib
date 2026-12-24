# Products of the root characters and Weyl discriminants

`Langlands.Endoscopy.TransferFactor.Global.rootProduct` proves
`RootProductStatement`. The source is Langlands and Shelstad, *On the
definition of transfer factors*, §§2.3.5, 2.6.5, 3.3 and 3.6, and Theorem
6.4.A (i)–(ii) for $\Delta_{II}$ and $\Delta_{IV}$
(`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

Let $L/F$ be the Galois splitting extension, let $R_H\subseteq R$ be
the two sets of roots in the common character lattice, and write $\gamma$
for the rational point in these coordinates. At each place $v$ the
chosen place above $v$ determines a restriction map on Galois groups.
In `local_data`, the compatibility `Above.restrict_apply` transports the
equivariance of the $a$-data and of $\gamma$ to the local action. The
embedding of $L$ in the completion also preserves $a_{-\alpha}=-a_\alpha$.
This is the first conclusion of the statement.

## The root characters

For each global orbit $O$ in $R\setminus R_H$, choose its representative
$\alpha$ and put $x_\alpha=(\alpha(\gamma)-1)/a_\alpha$. Regularity
gives $x_\alpha\ne0$. Equivariance gives
$x_{\sigma\alpha}=\sigma x_\alpha$, so $x_\alpha$ belongs to the
multiplicative group of the root field. Its diagonal idèle is fixed by
the stabilizer of $\alpha$.

The proof of `local_delta` groups the local orbits by the global orbit
containing their representative. `same_fiber` identifies the fiber of
$O$ with the local orbits on all the roots of $O$. If $\beta$ represents
one of them, `transporter` chooses a $\sigma$ taking $\alpha$ to $\beta$.
The identity `relativeIdeleAut_unitEmbedding` from
`Langlands.ClassFieldTheory.Global.IdeleCoefficientSequence` identifies
the chosen coordinate of the transported diagonal idèle with the image
of $\sigma x_\alpha$. This gives

$$
\Delta_{II}^{(v)}
=\prod_O\prod_{\beta\in\Gamma_v\backslash O}
  \chi_\beta^{(v)}(x_\beta).
$$

For each $O$, `IsChiLocalization.components` applied to this principal
idèle gives finite multiplicative support in $v$ for the inner product
and identifies its product over $v$ with $\chi_\alpha(x_\alpha)$.
The principal-idèle condition in `IsGlobalChiDatum` gives value $1$.
In `prod_deltaII`, the helper `finite_product` (induction over the finite
set of global orbits) preserves both conclusions for the product over $O$.

## The discriminants

For $S=R$ or $R_H$, the product
$P_S=\prod_{\alpha\in S}(\alpha(\gamma)-1)$ is nonzero; for $R_H$ the
regularity hypothesis on $R$ applies through $R_H\subseteq R$. In
`global_disc`, each Galois automorphism permutes the factors, as
witnessed by the root action and its inverse, and Galois descent gives
$P_S\in F^\times$. In `local_disc`, the commuting square `Above.square`
identifies its image in the local splitting field with the local root
product. Injectivity of the local field embedding therefore recovers the
image of $P_S$ under `descend`, so the local factor
`weylDiscriminant` raised to $m_v$ is $\sqrt{\|P_S\|_v^{m_v}}$.

Write $\|\cdot\|_v$ for the completion norm. The factor in the statement is

$$
(\Delta_{IV}^{(v)})^{m_v}
=\frac{\sqrt{\|P_R\|_v^{m_v}}}{\sqrt{\|P_{R_H}\|_v^{m_v}}},
\qquad
m_v=\begin{cases}2&v\text{ complex},\\1&\text{otherwise}.\end{cases}
$$

`prod_normalized` splits the support of $v\mapsto\|x\|_v^{m_v}$ for
$x\in F^\times$ between the finite set of infinite places and the finite
support at the finite places. Reindexing the latter from height-one
primes to number-field finite places gives Mathlib's
`NumberField.prod_abs_eq_one`. On this finite support `Real.sqrt_prod`
commutes the square root with the product (`prod_sqrt`). By `prod_disc`
the two square-root families thus have product $1$ and finite
multiplicative support. In `rootProduct`, `div_pow` writes the power of
`deltaIV` as this quotient, which has the same properties by
`finprod_div_distrib`.

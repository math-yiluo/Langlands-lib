# Action of the twist on the splitting product

`SplittingActionStatement` gives fixedness of the coroot product over any twist-stable set, over the inversion set of a commuting permutation and in particular for the actual Galois torus part `TransferFactor.splittingTorusPart` of the Langlands–Shelstad cocycle.

## Transported roots

For a field extension $K/F$ use a pinning over $K$ with Galois data on an affine group scheme $G/F$, and an isomorphism $e$ from the pinned torus to $T_K$ for a commutative group scheme $T/F$. Put $\beta_j=\alpha_j\circ e^{-1}$ and $\beta_j^\vee=e\circ\alpha_j^\vee$ for the transported roots and coroots. The action `SplittingAction` of an $F$-automorphism $\theta$ of $T$ consists of a permutation $b$ of root indices preserving positivity, with
$$
\beta_{bj}=\beta_j\circ\theta^{-1},\qquad \beta^\vee_{bj}=\theta\circ\beta_j^\vee.
$$
Use a family of units $a$ with $a_{\beta_{bj}}=a_{\beta_j}$. Only this part of the twisted $a$-data conditions enters this calculation.

## Fixed products

For each $b$-stable predicate $P$ on the indices the point
$$
\prod_{P(j)}\beta_j^\vee(a_{\beta_j})\in T(K)
$$
is fixed by $\theta$. For a permutation $\zeta$ commuting with $b$, take $P(j)$ to mean that $j$ is positive and $\zeta^{-1}j$ is not positive. This gives the torus calculation for a change of positive roots. For the Galois assertion use the precise indexing condition of `splittingTorusPart` that $j$ is positive and every $j'$ with $\beta_{j'}=\sigma^{-1}\beta_j$ is not positive. This last assertion uses the Galois action on the transported characters, without requiring a separate choice of its permutation on indices.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5, definition of the product, equation (2.2.2) and Lemma 2.2.2.

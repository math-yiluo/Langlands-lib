# The Borel codimension in Lie coordinates

`Langlands.Ngo.Local.DiscBorelCodimensionStatement` gives the numerical
identity for the Iwahori Lie lattice in the flag direction estimate.
Its motivation is the fixed flag dimension problem in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.7, pp. 46–47.

Fix a split pinning over a field $k$, with torus $T$ and positive Borel
$P$. In finite Lie coordinates $C$ of size $n$, over any extension field
$K/k$ let $W=C(\operatorname{Lie}(P)(K))\subseteq K^n$. Then
$$
n=\operatorname{rank}_{\mathbb Z} X^*(T)+2\dim_K(K^n/W).
$$
This identity comes from the height decomposition `PrincipalHeightStatement`
and the nonnegative grades in `PrincipalBorelIdentificationStatement`.
Opposite roots pair the nonzero grades, the zero grade contributes the
torus rank, and scalar extension preserves the Borel Lie dimension. No
restriction on the characteristic is imposed.

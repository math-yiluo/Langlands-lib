# The improved first factor at the identity twist

`IdentityFirstStatement` constructs a twisted pinning and a splitting frame for the identity action from the existence of an ordinary Langlands–Shelstad first-factor witness. With the resulting pinning and transported $a$-data, each such frame has a unique canonical improved first term at the restricted dual element, and its value equals `TransferFactor.deltaI`.

Let $F$ be a nonarchimedean local field of characteristic zero with algebraic closure $K$. Use a connected reductive group $G$, a maximal torus $T$, the simply connected cover $G_{\mathrm{sc}}$ of the derived group and the induced torus $T_{\mathrm{sc}}$. The hypothesis on the pinning data $d$, the $a$-data $A$ and $s_T\in\widehat T$ is the existence of a value in [the ordinary definition](../TransferFactor/SplittingInvariant.md). In particular this supplies an $F$-splitting of the cover, a splitting cocycle, and Galois invariance of the restriction of $s_T$ to the dual of $T_{\mathrm{sc}}$.

The theorem gives a [twisted pinning and frame](SplittingPath.md) on the cover and data $b$ on the characters of $T_{\mathrm{sc}}$ over $K$. They satisfy $b(\alpha\circ p)=A(\alpha)$ for all roots of $T$, where $p:T_{\mathrm{sc}}\to T$ is the natural map. For every frame with this twisted pinning and these data, [the canonical first term](CanonicalFirst.md) exists uniquely. The identity action fixes the entire torus, so the comparison with the ambient splitting invariant applies to the restriction of $s_T$ itself. This gives the equality of the improved and the ordinary evaluations of the splitting class. The assertion concerns the first term alone, before the exponent prescribed by a transfer convention.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.2 and 3.4, pp. 4–5 and 7, twisted splitting class and its improved pairing.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.3 and 3.2, splitting cocycle and ordinary first factor.

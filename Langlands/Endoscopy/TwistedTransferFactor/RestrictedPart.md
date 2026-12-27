# The splitting product over the restricted roots

`RestrictedPartStatement` rewrites the absolute inversion product in the splitting invariant as the image of a product in the fixed subgroup. Each positive restricted root whose inverse Galois translate is negative contributes its coroot norm evaluated at the scalar assigned to that root. The scalars on absolute roots need only agree with these scalars under restriction.

## Formula

Let $X$ be a splitting frame over a separable closure $K/F$. Write $j:S\to T$ for the inclusion of the full fixed subgroup, $\pi$ for restriction, $g$ for any [induced gauge](RestrictedGauge.md), and $y$ for the [coroot norm](CorootFibre.md). For the frame's isomorphism $e$, let $b$ on the character lattice of $T$ and $A$ on that of $S$ have values in $K^\times$, with $b(e_*\alpha)=A(\pi(\alpha))$ on the absolute roots. Then

$$
\operatorname{splittingTorusPart}(d,b,e,\sigma)=
j\left(\prod_{\substack{\beta\in R_{\mathrm{res}}\\ g(\beta)>0,\ g(\sigma^{-1}\beta)<0}}
y(\beta)(A(\beta))\right).
$$

Here the signs indicate membership in the positive system or its negative. The full restricted set is used, including divisible roots. The formula concerns the torus product alone. It is the regrouping of the absolute splitting formula by restriction that underlies the change of twisted $a$-data in Kottwitz–Shelstad, Lemma 3.4.1. In particular, all absolute coroots above a single restricted root contribute to the norm.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§2.1–2.2 pp. 3–5 and §3.4 pp. 7–8, splitting formula and coroot norm in the change of twisted a-data.

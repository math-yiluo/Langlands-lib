# Change of the improved first factor under twisted a-data

`FirstVariationStatement` gives the multiplier of the improved first factor under a change of twisted $a$-data over a nonarchimedean local field of characteristic zero. It is the product of the quadratic signs in Kottwitz–Shelstad Lemma 3.4.1. The type R3 roots coming from $H$ and the other roots failing to come from $H$ contribute on symmetric Galois orbits.

## Setting

Use the same twisted pinning, torus embedding and ambient dual point $s$ for two frames $X,Y$, with respective absolute data $a,a'$. Assume the terms $z,z'$ satisfy the [canonical first-term condition](CanonicalFirst.md) for the two frames. Let $R$ be the full restricted set in $X$ and $A,A'$ be $a$-data there. Require their pullbacks along restriction in $X$ to give $a,a'$ on the roots. No specialness condition relating the values at a root and its double is imposed.

For a restricted root $\beta$, let $n(\beta)$ be $s$ evaluated on the [sum of transported coroots](CorootFibre.md) above it. `IsTypeR3` means $\beta=2\gamma$ for some $\gamma\in R$. `ComesFromH` uses the criterion of §3.4, namely $n(\beta)=-1$ for type R3 and $n(\beta)=1$ for the other types. This is a test in the given dual coordinates. The statement does not construct an endoscopic group.

## Multiplier

`ContributesSign` selects the type R3 roots satisfying `ComesFromH` and the remaining types failing that test. On symmetric roots the condition is equivalent to $n(\beta)=-1$. The ratio $b_\beta=A'_\beta/A_\beta$ belongs to $F_{\pm\beta}^\times$. Then

$$
z'.\mathrm{value}=z.\mathrm{value}\prod_{\beta}
\operatorname{sgn}_{F_\beta/F_{\pm\beta}}(b_\beta),
$$

with one representative (`Quotient.out`) per symmetric Galois orbit satisfying `ContributesSign`. The [sign](OrbitSign.md) is $1$ for norms and $-1$ otherwise. The formula is for the improved term itself, before forming a relative factor.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, definitions of the three types and of coming from H, Lemma 3.4.1 and formula (3.4.1).

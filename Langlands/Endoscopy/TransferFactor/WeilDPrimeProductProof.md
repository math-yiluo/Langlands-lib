# The product of the pinned D and prime transfer factors

`Weil.deltaZeroDPrimeProduct` proves
[`Weil.DeltaZeroDPrimeProductStatement`](WeilNormalizationStatements.md)
for standard endoscopy and quasi-split $G$ over a nonarchimedean local field.
Fix [Weil transfer data](WeilRelativeStatements.md) for $D=(H,s,\xi)$ and
a pair $(\gamma_H,\gamma_G)$ with $\gamma_G$ strongly regular. Suppose that
$c$ and `c.invChi` are admissible for $D$ and that $c'$ is admissible for
$D'=(H,s^{-1},\xi)$. Then, for the same absolute value in both factors,
$$
\Delta_{D,0}(c)\,\Delta_0(D',c')=\Delta_{IV}(c)^2.
$$

Kottwitz and Shelstad, *On splitting invariants and sign conventions in
endoscopic transfer*, [§5.1, pp. 12–13 and §5.5, pp. 15–16](https://arxiv.org/pdf/1201.5658v1),
distinguish the two inversions. Formula (5.1.2) evaluates the inverse
pairing at the inverse $\chi$-data in $\Delta_{III_2,D}$. Inverting $s$
instead gives the prime factor $\Delta'_0=\Delta_0(D',c')$. The product
here precedes multiplication by the Whittaker scalar.

The proof uses [`deltaIIITwoDComparison`](WeilDeltaIIITwoDProof.md) at
$c$ and `c.invChi` to obtain
$$
(\Delta_{II}\Delta_{III_2,D})(\Delta_{II}\Delta_{III_2})=1.
$$
Next [`deltaZeroInverseDatum`](WeilInverseDatumProof.md) rewrites the
entire prime factor at $c'$ using the terms at $c$. Multiplying by
[`deltaZeroD`](Whittaker.md), the private lemma `product` regroups the
complex factors as
$$
(\Delta_I\Delta_I^{-1})(\Delta_{III_1}\Delta_{III_1}^{-1})
(\Delta_{II}\Delta_{III_2,D})(\Delta_{II}\Delta_{III_2})\Delta_{IV}^2.
$$
The first two pairs cancel because the Tate–Nakayama values are units.
The comparison above cancels the next four terms, leaving both copies of
the discriminant factor.

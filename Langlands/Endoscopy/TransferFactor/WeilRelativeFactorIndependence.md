# Independence of the relative factor for a quasi-split group

`Weil.relativeFactorIndependence` proves
[`Weil.RelativeFactorIndependenceStatement`](WeilRelativeStatements.md).
Fix data satisfying `Weil.IsQuasiSplitTransferData` and pairs
$(\gamma_H,\gamma_G)$ and $(\bar\gamma_H,\bar\gamma_G)$ with both $G$-points
strongly regular. The theorem gives uniqueness of the relative factor whenever
admissible choices exist.

By [`IsRelativeFactorValue`](Relative.md), the witnesses for $r$ and $r'$ give
admissible choices $a,a'$ for the first pair and $b,b'$ for the second. Writing
$\Delta_0(c)$ for the five-factor product at a choice $c$, the two values are
$$
r = \frac{\Delta_0(a)}{\Delta_0(b)}, \qquad
r' = \frac{\Delta_0(a')}{\Delta_0(b')}.
$$
Apply [`Weil.deltaZeroIndependence`](WeilRelativeIndependence.md) with the
strong regularity of $\gamma_G$ to identify the numerators and with that of
$\bar\gamma_G$ to identify the denominators. Applying `congrArg₂` to division
in $\mathbb C$ gives $r=r'$ without cancellation or a nonvanishing hypothesis.

The quotient formula for quasi-split $G$ and the independence of $\Delta_0$
come from R. P. Langlands and D. Shelstad, *On the definition of transfer
factors* (1987), §3.7, Theorem 3.7.A and the remark following its proof,
pp. 28–29 of `langlands-shelstad-1987-definition-transfer-factors`
(SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

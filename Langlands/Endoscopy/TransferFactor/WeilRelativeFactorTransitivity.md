# Transitivity of the relative transfer factor for quasi-split groups

`Weil.relativeFactorTransitivity` proves `Weil.RelativeFactorTransitivityStatement`
from [WeilRelativeStatements](WeilRelativeStatements.md). Fix `Weil.IsQuasiSplitTransferData`
over a nonarchimedean local field and three pairs $(\gamma_H^i,\gamma_G^i)$
with each $\gamma_G^i$ strongly regular. For any three values $r_{12},r_{23},r_{13}$
witnessed by `IsRelativeFactorValue`, the theorem gives $r_{12}r_{23}=r_{13}$.
The hypotheses supply admissible choices separately for each relative value.

## Proof

By [the quotient definition](Relative.md), the three witnesses give six choices.
Write $A,B,C$ for the values of `deltaZero` at the choices `a`, `b`, `c` in
Lean, where `a` and `b` come from $r_{12}$ and `c` comes from $r_{23}$.
At each pair [Weil.deltaZeroIndependence](WeilRelativeIndependence.md) identifies
the value at the second choice with the value at the first. Thus the three
quotients are $A/B$, $B/C$ and $A/C$.

Only $B$ needs to be nonzero for the cancellation. At `b`, strong regularity
of $\gamma_G^2$ and admissibility give
$$
\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV}\ne 0
$$
by [deltaQuasiSplitPart_ne_zero](QuasiSplitPartNonzero.md). Splitting this product
with `mul_ne_zero_iff` shows that $\Delta_I\Delta_{II}$, $\Delta_{III_2}$ and
$\Delta_{IV}$ are nonzero. Since $\Delta_{III_1}$ is a complex unit, inserting it
after $\Delta_I\Delta_{II}$ gives $B\ne 0$. Reassociating the second division
and applying `div_mul_cancel₀` now gives
$$
\frac{A}{B}\frac{B}{C}=\frac{(A/B)B}{C}=\frac{A}{C}.
$$

This is the quasi-split case of R. P. Langlands and D. Shelstad,
*On the definition of transfer factors* (1987), Lemma 4.1.A. The proof uses
the quotient formula in §3.7 and the independence remark following Theorem 3.7.A.
The general inner-form argument with the torus $V$ lies outside this theorem.
See pp. 28–29 of `langlands-shelstad-1987-definition-transfer-factors`
(SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).

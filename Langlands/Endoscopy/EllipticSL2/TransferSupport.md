# Support of elliptic transfer and extension by zero

For $G=\mathrm{SL}_2(F)$ the determinant is one, so the characteristic
polynomial discriminant `traceDiscriminant` is $D(\delta)=\operatorname{tr}(\delta)^2-4$.
Write $D_T(a+b\sqrt d)=4db^2$ for its [torus expression](Regularity.md).
In the setting of the [regular transfer formula](RegularTransfer.md),
`tsupport_regularTransfer_subset` gives the following inclusion for every
compactly supported $f$ and the function $g$ given by that formula with
zero values on singular elements.
$$
  \operatorname{tsupp}(g)\subseteq
    D_T^{-1}\bigl(D(\operatorname{tsupp}(f))\bigr).
$$
Here $\operatorname{tsupp}$ denotes the closure of the nonzero set.
Trace is cyclic, and the two representatives have the trace of the
embedded torus element. If $D_T(z)$ lies outside the indicated image,
both group integrands vanish everywhere. The image is compact and closed,
so the inclusion passes to topological supports.

In particular, suppose every matrix in the topological support of $f$
satisfies $\operatorname{tr}(\delta)^2\ne4$. Then
`regularTransfer_zero_near_singular` proves that $g$ is zero on a
neighborhood of each singular point. With the hypotheses of the
[regularity theorems](Regularity.md), `regularTransfer_continuous` and
`regularTransfer_locallyConstant` thus give continuity and, in the
nonarchimedean locally constant case, local constancy on the whole torus.

These are consequences of the elliptic formula in Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, (2.5.1).
The argument does not assign limiting values for tests whose support
meets the singular set.

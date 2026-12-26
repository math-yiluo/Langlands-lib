# Auxiliary transfer from the relative Weil section for elliptic SL₂

Use the nonsquare quadratic algebra $E=F[\sqrt d]$ over a nontrivially
normed field of characteristic zero. Let $\chi$ be continuous χ-data,
$r$ a continuous cocycle for the induced dual torus on $W_u$, and $\eta$
its first coordinate on $E^\times$. The test function twist
`auxiliaryTwist` is $\rho=\eta^{-1}$. Thus `lambdaOne` is $\eta$ on
scalars, and the restriction of `auxiliaryThirdTwo` to scalars is
$\lambda_1^{-1}$.

`auxiliaryDeltaZero` specializes the product of Langlands and Shelstad,
*On the definition of transfer factors*, §§1.1 and 3.5. With $z=y/\bar y$
it uses the same splitting sign, root term, relative class sign and
absolute discriminant as `SL2.deltaZero` for `topologicalChoice`. The
fourth term in the product, $\Delta_{\mathrm{III}_2}$, is evaluated
directly at $y$ by the inverse first coordinate of `auxiliaryChiSection`.
The product is zero if $z$ and $\delta$ do not match.

Assume `LocalClasses d` and that $u$ is a non-norm. The ordinary comparison
`sl2Transfer` identifies the torus term with the inverse restriction of
$\chi$. By `auxiliaryThirdTwo_apply` the new term is this torus term at
$z$ times $\rho(y)$. Consequently

$$
 \Delta_{0,\mathrm{aux}}(y,\delta)=\Delta_0(z,\delta)\rho(y).
$$

This proves the scalar transformation law. Since `topologicalChoice_independent`
allows any other non-norm, χ-data and scale of a-data with fixed pinning,
the ratio multiplying the product for new auxiliary character $\eta'$ is
$\eta(y)/\eta'(y)$, also as a multiplicative identity where both products
vanish. The Tate and classical product comparisons identify the result
with `pinnedAuxiliary` times `rootFactor`. On the pullback to the root
cover this becomes `pinnedRoot` times `auxiliaryMu` times `rootFactor`.

`TransfersWeilAuxiliary` expresses the regular orbital identities for
every auxiliary lift, with the product multiplied by $L^{-1}$. Replacing
the summands by the preceding classical expression gives
`TransfersAuxiliary` for $\rho$ and the inverse restriction of $\chi$.
Applying `transfersAuxiliary_iff` gives exactly `TransfersRoot` under
`auxiliaryComparison`. This comparison uses the same measures throughout
and imposes no normalization equation on $L$.

# Half-shift cancellation on a part of a block

This module combines the rank-one calculation of `RootCorrectionProof` with a calculation in the endomorphism algebra for `ClearedPart`.

Write $B,C$ for the return operators at zero and at half the displacement. Set $X=J(0)^{-1}J(l)T$ and $W=BX$. Assume $W=bN$, $mBW=aW$ and $nCW=cW$ with $a,b,c$ nonzero and $B,C$ invertible. Then $B^{-1}W=(m/a)W$ and $C^{-1}W=(n/c)W$. In particular $X$ is a scalar multiple of $W$, so $C^{-1}X=(n/c)X$. This proves

$$
 \frac{c}{b} B C^{-1} X = nN.
$$

The argument imposes no commutativity on the ambient algebra and no global scalar hypothesis on the two returns.

For the rank-one data of `ClearedPart`, $b=r(0)r(l)$ and $c=r(l/2)^2$ in displacement notation. The identity `factors_half` expresses $c/b$ as the product over the chamber roots of `halfCorrection` applied to the relative shifts. Each such correction has value one and derivative zero at zero.

To pass to a scalar weighted sum, test the smooth operator family with a continuous linear functional. A smooth bump supported in a sufficiently small closed ball gives a global smooth scalar family satisfying the wall conditions and agreeing with the test near zero. This adapts the cutoff argument of `BanachWeightProof`. The scalar test has the tested limit by continuity. The root correction theorem now preserves that limit after multiplying by the half corrections.

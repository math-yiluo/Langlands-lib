# Detecting growth by a shifted leading coefficient

`bound_open` proves the open-ray estimate needed in the bounded-coefficient argument of Wallach, *Real Reductive Groups I* (1988), §5.5.2, pp. 152–153. Let \(I_\nu=I(\sigma,\nu)\) be minimal normalized induction from a finite-dimensional irreducible unitary representation. Suppose there is a nonzero Harish-Chandra vector \(a\) such that for each Harish-Chandra vector \(y\), the coefficient \(\langle a,I_\nu(g)y\rangle\) is bounded on the group.

## Nonvanishing at the identity

`translate_bounded` takes smooth representatives using `normalizedInductionSmoothComparison`. The representative of \(a\) is nonzero somewhere on \(K\), since otherwise it is zero by covariance. Translate by the inverse of such a point. The resulting section \(F\) has \(F(1)\ne0\), and compact unitarity transfers the same bounds by left translation of the group variable. For the multiplier \(h\) of `UnitaryCoinvariantShift`, any smooth representative \(A\) of the shifted vector \(hF\) has \(A(1)=h(1)F(1)\ne0\). Indeed, `mul_eval` upgrades the almost everywhere product formula on \(K\) to pointwise equality by continuity and full support of Haar measure.

## The limit detects this value

The zero group of the compact Levi is compact, so continuous coefficients give every required integrability condition for temperedness. At the shifted parameter \(\tau=\nu+\mu\) in the open cone, `eval_zero` adapts `LanglandsClassification.InducedLeadingCoefficients` to retain the specified section \(A\). Take the Haar measure from `temperedOppositeCoefficientLimit` and the nonzero opposite intertwiner for this measure from `temperedOppositeIntertwining`. Choose a vector with nonzero image and translate it by a compact element so the smooth image has nonzero value \(b\) at the identity. Write \(x\) for this translated input.

For every strictly positive \(H\) and every \(m\in M\), the scalar integral formula and Levi covariance identify the limit of
\[
 e^{\rho(tH)-\tau(tH)}\langle A,I_\tau(\exp(tH)m)x\rangle
\]
as \(t\to+\infty\) with \(\langle A(1),\sigma(m)b\rangle\). The evaluation \(A(1)\) is an admissible compact-finite test for this integral. If all the normalized coefficients tend to zero, irreducibility and \(b\ne0\) force \(A(1)=0\).

## The estimate

The shift identity converts the displayed expression into the coefficient against \(F\) with input \(hx\), multiplied by \(e^{\rho(tH)-\nu(tH)}\). Both products are Harish-Chandra vectors. If \(\operatorname{Re}\nu(H)>\rho(H)\), its norm is bounded by a constant times \(\exp(t(\rho(H)-\operatorname{Re}\nu(H)))\), which tends to zero. This applies to every input and every Levi element, contradicting nonvanishing at the identity. Hence \(\operatorname{Re}\nu(H)\le\rho(H)\).

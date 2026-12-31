# Proof of the twisted kernel entry formulas

`InductionEntries.inductionEntries` proves `InductionEntries.Statement`.
Write \(A_m\) for the action `adU` of the twisted Levi point \(j(m)\)
on \(U\), and \(\alpha\) for the ambient twist. The chart identities
\[
 A_m(u)j(m)=j(m)\alpha(u),\qquad j(bm)=i(b)j(m)
\]
give \(A_{bm}=A_b\circ A_1^{-1}\circ A_m\). Indeed, conjugation by
\(i(b)=j(b)j(1)^{-1}\) acts on \(U\) by \(A_b\circ A_1^{-1}\).

By `ParabolicChart.modulus`, multiplying the pushforward of \(du\) under
\(A_m\) by \(r(m)^2\) recovers \(du\). The Haar character of \(A_m\)
has the same property by `mulEquivHaarChar_smul_map`. Evaluating both
identities on a compact neighbourhood of the identity allows cancellation
of its finite positive pushforward measure. Thus the Haar character is
\(r(m)^2\). Multiplicativity and positivity give
\(r(bm)=r(b)r(m)/r(1)\), accounting for the action at the twisted origin.

For fixed \(x,k\), the map
\((m,u)\mapsto x^{-1}j(m)\alpha(uk)\) is the chart's closed product
embedding followed by right translation by \(\alpha(k)\) and left
translation by \(x^{-1}\). The pullback of \(f\) therefore has compact
support and is locally constant. Applying `SchwartzBruhat.partialIntegral`
over \(U\) and multiplying by the locally constant factor \(r(m)\) gives
the Levi test \(B(x,k)\). `Values` determines it uniquely pointwise.

Apply `commonCompactOpenBiInvariance` twice to \(f\), first to obtain
a compact open level \(D\), then to obtain one \(J\subseteq\alpha^{-1}(D)\).
Replacing \(x\) by \(xh\) for \(h\in J\) multiplies the argument of \(f\)
on the left by \(h^{-1}\in J\). Replacing \(k\) by \(kh\) for
\(h\in J\cap K\) multiplies it on the right by \(\alpha(h)\in D\).
This proves both invariances with the same \(J\).

For covariance, set \(t=A_m^{-1}(a^{-1})\). Since
\(j(m)\alpha(t)=a^{-1}j(m)\), the integrand for
\(B(i(b)ax,k)(bm)\) equals that for \(B(x,k)(m)\) with \(u\)
replaced by \(tu\). Left invariance of \(du\) leaves just the factor
\(r(b)/r(1)\) from the root identity.

Finally `ParabolicChart.integrable_constant` justifies writing the
product integral in `ParabolicChart.constant` with \(K\) on the outside.
Combining \(\alpha(u)\alpha(k)=\alpha(uk)\) and moving the scalar factors
through the integrals gives \(\int_K\omega(k)B(k,k)(m)\,dk\).

The section normalization comes from J.-L. Waldspurger, *La formule
des traces locale tordue*, arXiv:1205.1100v2, §2.5 (3), p. 37. The
diagonal uses the constant term in §5.4, p. 125, with \(\omega(k)\)
and the chart's measures (`waldspurger-2012-formule-traces-locale-tordue`,
PDF SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).

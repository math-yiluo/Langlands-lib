# Radial twists in the modified gamma factors

For real and complex character data \(d\), write \(D_d\) for the
entire denominator of the local factor \(L(s,d)\). The definitions
`realModifiedGamma` and `complexModifiedGamma` use
\[
   \epsilon(s,d,\psi_a,dx_c)\frac{D_d(s)}{D_d(1+s)}.
\]
Here \(c\) is an arbitrary positive Haar scale. When \(dx_c\) is
self-dual for \(\psi_a\), the expression on the regular locus is the
modified gamma factor \(\epsilon(s)L(1+s)/L(s)\) of AGIKMS v3
§1.7, pp. 24–25. This choice of measure enters the spectral epsilon
factor in §F.3, p. 205. Changing the scale changes the epsilon term
even at regular arguments. The formulas in Lean use total field
division. No assertion about the
analytic value at a pole follows from a pointwise equality there.

Suppose \(e\) has zero exponent and the same real parity or complex
weight as \(d\). Let \(v\) be the exponent of \(d\). Then the displayed
factor at \((d,s)\) equals the factor at \((e,s+v)\). Indeed, the
arguments of the reciprocal gamma functions agree by addition of the
shift. For epsilon, the polar character formula absorbs the radial
part into the scaling power of the additive parameter. Its base is
positive, and the power uses twice the exponent in the complex case.
This proves `realModifiedGamma_shift` and `complexModifiedGamma_shift`
for every positive measure scale.

The two `EntryBlock` computations expand the pinned function on a
singleton using `WallSpectrum.pinned_single` and the singleton
formulas for epsilon and the local factor. Finally,
`realQuotientBlock_shift` and `complexQuotientBlock_shift` apply the
translation to the quotient of two full characters with exponents
\(v_i,v_j\). The pinned factor for the compact quotient is evaluated
at \(s+(v_i-v_j)\). These last equalities use the self-dual scales of
`ArchimedeanEntryWeights` and, over the complex field, the additive
parameter induced from the real one. This identifies the scalar on one
pair in the complete linear flag comparison of Theorem 1.8.1, p. 27.

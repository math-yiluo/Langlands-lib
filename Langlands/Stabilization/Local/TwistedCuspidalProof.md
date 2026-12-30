# Proper induction and cuspidality at each height

`twistedCuspidal` proves [TwistedCuspidalStatement](TwistedCuspidal.md).
It makes explicit the last step of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VIII.4.4, p. 977. Write \(c\)
for the normalized constant term from \(\tilde M\) to \(\tilde R\) on compact
orbital classes and \(c^*\tau=\tau\circ c\) for the induced form. The
argument assumes the descent data of `InducedRows`, including strict
inclusion \(\mathcal A_{\tilde M}<\mathcal A_{\tilde R}\).

## Comparison on the whole compact quotient

For a geometric distribution \(\tau\) on \(\tilde R\), choose a presentation
by the transfer sum. For each lower endoscopic integral \(J_l\), summing
\(J_l\) after the individual transfers gives \(J_l\) of the total transfer
by linearity. Thus the weighted sum kills the transfer kernel. With the
ambient kernel condition, compatibility of transfer with induction and
individual endoscopic descent, [endoscopic induction](Weighted/EndoscopicInductionProof.md)
puts \(c^*\tau\) in the transfer image on \(\tilde M\), hence in its geometric
space. It also computes the ambient endoscopic integral by the descent
sum of vol. 1, II.1.15(1), p. 258. Applying `endoscopicIntegral_transfer`
to the chosen presentation identifies the lower integral in that sum
with \(J_l(\tau)\).

The ordinary descent hypothesis of II.1.7, p. 199, uses the same
coefficients and constant terms. For a nonzero coefficient,
[`descentGeometryLaws`](Weighted/DescentGeometryProof.md) gives
\[
 \mathcal A_{\tilde M}+\mathcal A_{\tilde L}=\mathcal A_{\tilde R}.
\]
If \(\mathcal A_{\tilde L}=\mathcal A_{\tilde G}\), the left side would be
\(\mathcal A_{\tilde M}\), contrary to strictness. The `prior` and `domain`
fields now allow local induction on this lower triplet. Surjectivity of
the distribution and test coordinates for the Haar lines turns the
measured comparison into equality of the lower functionals on \(\tau\).
The zero coefficients contribute nothing, so `InducedRows.induced` gives
\[
 I_{\tilde M}^{\tilde G,\mathcal E}(c^*\tau)
   =I_{\tilde M}^{\tilde G}(c^*\tau)
\]
as forms on all ambient compact orbital classes.

## Isolating one component

Write \(P_a\) for the compact component at height \(a\). For \(f\) in the
specified domain of \(\epsilon\), the geometric evaluation in
[the measured defect formula](TwistedMeasuredDefectProof.md) gives
\[
 \left(\sum_a c^*\tau\circ P_a\right)(\epsilon(f))=0.
\]
The sum of functionals has finite support. To isolate a summand take
\(\tau\) to be the regular orbital evaluation at \(p\) in \(\tilde R\).
[`sourceExtensionLaws`](Weighted/SourceExtensionProof.md) identifies
this form with the restriction of a geometric almost compact orbital
form, so the displayed equality applies.

Let \(h\) be the affine Levi height projection. A compact representative
of \(P_a q\) is the slice of a representative of \(q\) by the indicator
of \(a\). A second cut by the same indicator fixes it. By
[`leviHeightLaws`](Weighted/LeviHeightProof.md), its normalized constant
term is therefore fixed by the pulled-back indicator. The orbital
height law multiplies its value at \(p\) by
\(1_{\{a\}}(h(H_{\tilde R}(p)))\). Thus \(c^*\tau\circ P_a\) is the zero
functional unless \(a=h(H_{\tilde R}(p))\). At that one height the sum
reduces to its single possible summand, whose value on \(\epsilon(f)\)
therefore vanishes too. Regular orbital evaluations separate the compact
quotient on \(\tilde R\), proving \(c(P_a\epsilon(f))=0\) for every \(a\).

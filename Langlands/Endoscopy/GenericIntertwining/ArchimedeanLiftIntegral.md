# Normalized smooth integrals for a Weyl lift

The ratio construction compares all compact labels with a common source.
To evaluate an integral one needs the actual lift, its domain of integration
and the representation induced from its source. This module derives the
individual integral formula from the comparison in `ArchimedeanSmoothSystem`.

For a lift \(w:P\to Q\), `MeromorphicFamily.SmoothIntegral` requires weak
holomorphy in the smooth picture on the regular domain and an integral
continuation \(J\) for the given measure. The family must be regular at the
imaginary parameters and agree meromorphically with \(cJ\) for the given
meromorphic scalar \(c\). Under unitarity, `SmoothIntegral.meromorphic`
gives meromorphy of every smooth picture coefficient against a continuous
linear functional. `SmoothIntegral.integral` proves integrability of the
kernel and the formula
\[
 (A(t)F)(g) = c(t)\int (w.\mathrm{kernel}\ F\ g)(n)\,d\mu(n)
\]
for every smooth \(F\) and every \(g\), where \(t\) lies in the regular
domains of \(A\) and \(c\) and in the interior of the weight integrability
region. Indeed, the zero shift exhibits \(t\) in the continuation domain.
Specializing the meromorphic comparison there gives equality of continuous
operators, and the initial formula for \(J\) gives the displayed identity.

`Normalization.onLift` transports a ratio family along an equality of
lifts. Its domain pulls back to the system domain, and `onLift_apply`
identifies its outputs as functions. For a compact representative, the
unit source label `CompactLabel.baseLabel` gives `atCompactLift` with the original source and the
literal transported target. Extensionality gives `atCompactLift_op`.
`Smooth.onLift` and `Smooth.atCompactLift` exhibit the root volume and
the multiplier of a smooth normalization in these formulas.

# The compact diagonal formula for the induced twisted character

`InductionTrace.Statement` deduces `CentreInduction.NormalizedTrace` from
the twisted Iwasawa change of variables, the compatible Levi test
entries and the evaluation theorem for the section kernel
(`TwistedIwasawa.Statement`, `InductionEntries.Statement` and
`InductionKernel.Statement`).

Let \(L\) be a source Levi chart over a nonarchimedean local field of
characteristic zero, with admissible characters on the ambient and Levi
spaces. Fix height coordinates \(e\) onto a full lattice, a tempered
twisted Levi representation \(\tau\), and a compact picture satisfying
`SameRestriction` and `Induces`. For each imaginary parameter \(\nu\)
and each ambient Schwartz–Bruhat test \(f\), if \(g\) is a Levi
Schwartz–Bruhat test with values equal to the chart's normalized
constant term of \(f\), then
\[
 \operatorname{tr}\big(P_\nu(f)P_{\mathrm{origin},\nu}\big)
   = \tau.\mathrm{traceAt}(e,\nu)(g).
\]
Both sides use the chosen Haar measures. The character on the compact
variable occurs in the constant term, and the phase on the Levi occurs
in the imaginary twist. The identity concerns the unshifted ambient test.

This is the character calculation derived from the action in
Waldspurger, *La formule des traces locale tordue*, arXiv 1205.1100v2,
§2.5 (3), p. 37. Taking the trace on fixed sections turns the compact
kernel into its diagonal by cyclicity. This supplies the induction
identity used before applying central translations in `CentreInduction`.

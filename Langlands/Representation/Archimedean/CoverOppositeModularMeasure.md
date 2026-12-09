# Modular density on the opposite logarithmic chart

Let \(p:\widetilde G\to G\) be a finite central cover and \(P\) a
minimal parabolic pair. Let \(H\) be the lifted contracting parabolic and
\(\widetilde K\) the lifted maximal compact. Inverting the compact-first
Iwasawa factorization gives \(\widetilde G=H\widetilde K\).

Write \(w(hk)=\Delta_H(h)\), with Mathlib's modular character convention.
For \(Y\) in the opposite nilradical Lie space, the density
`coverOppositeChartDensity` is \(w(\widetilde{\exp}(Y)^{-1})^{-1}\).
The measure \(\Lambda=\texttt{coverOppositeModularMeasure}\) multiplies the
compact chart measure by this continuous, positive and finite density.

For a locally compact, second countable Hausdorff cover and a left Haar
measure on \(\widetilde K\), `map_oppositeDilation_coverOppositeModularMeasure`
gives
\[
(D_s)_*\Lambda
 = \frac{\Delta_{\widetilde G}(a_s^{-1})}{\Delta_H(a_s^{-1})}\Lambda ,
\]
where \(a_s\) is the lifted split exponential of \(s\) times the regular
element and \(D_s\) is its conjugation action in logarithmic coordinates.
All measures use the Borel structures.

Extend a nonnegative measurable test function times the density by zero
outside the chart. The compact modular integration rule applies to the
product of \(w\) and the extended function of the inverse coset.
Haar inversion on \(\widetilde K\) converts the resulting right translation
into left translation on \(\widetilde G/H\). The left action of \(a_s\)
preserves the chart and its complement. On the chart, the subgroup
covariance of \(w\) cancels the translated density against the original
density up to \(\Delta_H(a_s^{-1})\). Testing with all nonnegative Borel
functions identifies the two measures.

This is the modular change of variables for the opposite-cell integral
used by Bernstein–Krötz, *Smooth Fréchet Globalizations of Harish-Chandra
Modules*, arXiv:0812.1684v3, Theorem 12.2, pp. 57–58.

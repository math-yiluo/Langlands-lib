# Induction on the groups in the rational sum

Arthur, *A stable trace formula II. Global descent*, §2, pp. 25–26,
compares Corollary 2.2(a), formula (2.8), with invariant descent (1.4),
§1, pp. 12–13. The following conditional equivalence isolates the part
of that comparison using Global Theorem 1 only on smaller groups in
the sense of II, p. 15. The coefficients belong to one simultaneous
solution of the recursion in *A stable trace formula I. General
expansions*, §7, (7.1)–(7.4), pp. 92–94.

Fix `Y : MeasuredSystem X C e hc hb`. The predicate `Y.Smaller` asks
for an induction step from the ambient group to each group in a slice
with nonzero quotient indicator. Both alternatives of `InductionStep`
are allowed. There is no condition at weight zero. The induction
hypothesis ranges over all quotient presentations of cases in `X.cases`.
The kernel equality in a measured slice's ordinary projection gives
such a presentation. Substituting that equality preserves the character,
tests, basis and coefficient family of the slice, so its membership in
the simultaneous system gives access to the smaller-group comparison.

Assume `Y.Smaller`, this induction hypothesis and the coefficient
recursion statement. The elliptic inputs for each slice and the support
argument of `CoefficientFamilies.eqOn_unipotent` then give equality
of the two coefficient functions throughout its unipotent basis.
Consequently the inner functions of the rational class agree, including
their zero extensions. The orbit and rational component denominator
are identical on the two sides.

For an admissible ordinary label, assume also the invariant descent and
unipotent inputs of `MeasuredSystem.descent`. Rewriting by the inner
function equality gives finite support for the weighted endoscopic sum
and identifies its value with the ambient invariant coefficient. Thus
(2.8) is equivalent at this label to the ambient equality of elliptic
coefficients. In particular this applies on the extended elliptic set of
Corollary 2.2(a). The equivalence leaves open which side to establish
independently. The result assumes the measured data and the induction
step and gives no reduction in size for a central semisimple part.

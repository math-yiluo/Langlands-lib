# Regular support with the original Haar measures

`Unramified.PinnedRegularLaurentStatement` gives a conditional form of
the regular comparison in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §3.8 p. 141 and §§6.1–6.5 pp. 158–174. The paired
coefficient in the descent uses the inverse prescribed in the *Errata*,
§1 p. 1, for §3.7 and the first equality on p. 171. See
[the coefficient computation](DescentCoefficient.md). The formulation
on evaluations and their span is for the passage to distributions in
Mœglin–Waldspurger, II.4.2–4 pp. 301–304.

Fix a model field `U` with `U.F` of characteristic zero. Write
κ for the residue field of `U.F` and p for its characteristic.
For a rank bound N the hypotheses are p > 2, `WaldspurgerGood N p`,
weighted facet independence, and the [standard and paired Lie
inputs](LaurentInputs.md) over κ((t)) of ranks at most N. The latter
encode the local equations used in the comparison with the Lie
results of Halleck–Dubé, Theorems 16.6 and 17.9 pp. 152 and 174.

For each member of a family of `InducedRegular` data and each regular
argument one also assumes a [support presentation](PinnedPositiveSupport.md).
In the vanishing case it controls the original transfer and the
auxiliary transfers at attained heights. In the compact case it
includes the pinned descent geometry, the local models for the two
specializations, and the [measure comparisons](PinnedPositiveExpansion.md).
The common positive subgroup mass allows different maximal compact
volumes. Existence of these presentations throughout the unramified
range remains a hypothesis.

The first conclusion is equality of the endoscopic and transferred
sums at every regular argument. The second supplies comparison data
for the family, equality `OnRegular`, and both evaluation formulas
identifying the two forms with their respective sums. The forms agree
on the linear span of the regular evaluations. Extension beyond this
span requires a separate argument.

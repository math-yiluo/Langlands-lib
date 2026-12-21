# Strongly regular comparison from covers and local Lie equations

`Unramified.RegularCoverStatement` is a conditional version of the
strongly regular comparison in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §3.8, p. 141. It combines the alternatives and the
coefficient comparison in §§6.1–5, pp. 158–174 with the auxiliary
translations of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.4.2–4, pp. 301–304. The paired comparison
in [compact descent](CompactLieDescent.md) uses the corrected
coefficient of §3.7 and §6.3 (*Errata*, §1, p. 1).

## Scope of the statement

Fix a `ModelField` with base field \(F\) of characteristic zero and
write \(p\) for the characteristic of its residue field. Suppose
\(2<p\) and `WaldspurgerGood N p`. Assume cover reduction, the
comparison of torus measures for the cover, and weighted facet
independence. For an arbitrary family of [induced regular
data](InducedRegular.md) over \(F\), choose a
[geometric presentation](RegularGeometry.md) for every regular generator.
In particular the auxiliary rows occurring in stable subtraction are
part of the hypotheses.

The two Lie hypotheses use the local equations of
[CompactLocal](CompactLocal.md), following Halleck-Dubé, *The weighted
fundamental lemma for non-split groups*, Theorems 16.6 and 17.9,
pp. 152 and 174. At compact arguments `StandardSource` requires the
ordinary equation on the barred faces of nonzero determinant, and
`PairedSource` requires the stable equation for each induced pair.
Both apply to the main transfer and to all auxiliary nodes. The common
rank bound \(N\), the splitting quotient tests and the lattice conditions
are part of the local models. These conditions do not establish the
existence of the group descent charts or the required exponential range.

## Conclusion

For each regular generator the endoscopic sum equals the transferred
sum. There is a single family of comparisons on distributions for which
`RegularData.OnRegular` holds and evaluation on each such generator
recovers both sums separately. This keeps the two evaluation identities
needed to use the comparison on regular support. The statement does
not assert equality on singular generators.

The reduction to [RegularDescent](RegularDescent.md) uses
`RegularGeometry.cases_of_models` and toral orbit closedness. The
residue characteristic on the extension can be read from the common
integer model for the base valuation and the restriction of the extension
valuation. A natural number has zero residue precisely when it is a
nonunit there.

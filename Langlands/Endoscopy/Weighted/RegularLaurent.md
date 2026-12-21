# The two Lie inputs and strongly regular support

`Unramified.RegularLaurentStatement` is a conditional reduction of the
regular identity in Waldspurger, *À propos du lemme fondamental pondéré
tordu*, §3.8, p. 141. It uses the two expansions in §§6.1–5,
pp. 158–174 and the inverse in the paired coefficient specified in
*Errata*, §1, p. 1. The distribution formulation uses the regular
generators in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.4.2–4, pp. 301–304.

## Hypotheses

Let the field \(F\) of the valuation model have characteristic zero,
residue field \(\kappa\) and residue characteristic \(p>2\). Fix \(N\)
with `WaldspurgerGood N p`. Assume `WeightedFacetIndependenceStatement`
for the change of characteristic and the two [Laurent inputs](LaurentInputs.md)
of rank at most \(N\). These are the integral equations over
\(\kappa((t))\) from Halleck-Dubé, *The weighted fundamental lemma for
non-split groups*, Theorems 16.6 and 17.9, pp. 152 and 174.

For each member of a family of [`InducedRegular`](InducedRegular.md)
data assume the existence of a [`RegularGeometry`](RegularGeometry.md)
at each regular generator. The excluded and ramified cases impose their
respective support and cancellation data. The compact case includes
the main and auxiliary cover presentations, their relation to the
barred Lie rows and the local comparison models. This is a geometric
existence hypothesis. In particular the splitting and lattice tests
are still required. The group exponential bound is part of the induced
data. No simultaneous choice of charts across generators is assumed.

## Conclusion

For each regular generator the sum of the stable terms over elliptic
lifts equals the sum of the transferred twisted integrals over matching
rational classes with their component divisors. The assertion gives a
single comparison for each induced datum with both evaluations
identified separately. The corresponding two linear forms agree on
\[
  \operatorname{span}_{\mathbb C}
  \{\operatorname{eval}(j): j\text{ a regular generator}\}.
\]
This span consists of finite linear combinations. The statement makes
no assertion about a limit to a singular class.

The reduction through [`RegularCoverStatement`](RegularCover.md) uses
`coverReduction_proof` and `coverTorusMeasures` for the two geometric
comparisons of the cover. The two specialization lemmas of
`RegularGeometry` supply all of the Lie equations in that statement.
The assertion on the span follows by linearity from the two evaluation
identities and equality of the scalar sums.

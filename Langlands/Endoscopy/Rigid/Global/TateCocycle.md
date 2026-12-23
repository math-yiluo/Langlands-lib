# The three components of a Tate cocycle

`Index.TateCocycle` is a normalized two-cocycle of the finite quotient
$Q=\operatorname{Gal}(E/F)$ with coefficients in `TateValue`. Its three
components implement the projections in Kaletha, *Global rigid inner
forms* (2018), §3.1, after the inclusion of $S$-idèles into full idèles.

* `globalComponent` takes the common idèle class and uses `galEquiv` to
  express the result as a `RelativeIdeleCocycle` on field automorphisms.
  Its value is independent of the place used to read the class, by
  `globalComponent_apply`. Equivariance follows because a permutation of
  the places leaves the common class unchanged.
* `localComponent` restricts to the decomposition group at $v$ and
  evaluates at the chosen lift. This is the component of the Shapiro
  map in §3.1. The chosen lift is fixed under the restriction, so the
  cocycle law becomes the one with idèle action `localIdeleAction`.
* `ratioComponent` applies `TateValue.toRatios` to each cocycle value.
  Equivariance after inflation gives the law for `RatioCocycle`.

`TateCocycle.finiteClass` applies the Kummer boundary and the cup product
with $\Psi(\mathrm{id})$ of §§3.2–3.3 to the ratio component at an
admissible level. An equality of ordinary second cohomology classes
provides a comparison cochain by
`NormalizedTwoCocycle.exists_cochain_of_cohomologyClass_eq`. Its image
under `toRatios` satisfies the hypothesis of `RatioCocycle.finiteClass_congr`.
Thus `TateH2.finiteClass` may choose any normalized representative, as
proved by `TateCocycle.finiteClass_cohomologyClass`.

These maps apply to arbitrary cocycles with the indicated coefficients.
Specifying the fundamental classes in the first two components and
constructing a simultaneous lift are separate steps.

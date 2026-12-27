# Stable terms on the two descriptions of an ordinary Levi pair

James Arthur, *A stable trace formula I. General expansions*, §10,
pp. 132–135, applies Lemma 10.2 to the difference (10.6) to obtain
(10.8). The lemma acts on a family of numbers constant on the relevant
orbits. The argument with the enlarged set of places on pp. 139–140
uses the same change of indices for (10.12).
`OrdinaryPairClassesStatement` gives a sufficient condition for this
constancy in terms of individual stable coefficients and local values.
It uses the two ranges of the recursion of §7, pp. 90–97.
All groups and test data here are over a number field in the
universe-zero formulation.

## The two possible summands

* Fix a quasi-split auxiliary group, a test and a Levi index in
  `GeometricLeviExpansion`. Assume `StableLocal` and the restriction
  laws on each Levi defining the inner induced domain. That domain
  lies in the stable basis. Evaluating the stable row gives the sum
  over this domain of the orbital residual coefficient \(b\) times
  the local stable value for the identity datum, as in (10.5).
* For `OrbitalLevis.Level`, take quasi-split Levis, tests and
  unramified stable values satisfying `StableInputs`. These include
  the elliptic inputs, the preimage bound, stability of the first
  factor of a stable product, smaller elliptic vanishing and largeness
  for the tests. At a fixed Levi assume finite support of the products
  on the enlarged stable basis. Then `stableSummand` equals the sum on
  that basis of \(b_{\mathrm{ell}}\) times `levelStableValue`. The
  latter sums the unramified value times the original endoscopic test
  value over the fibre of the product map.

These equalities are before multiplication by the outer Weyl ratio.

## Passage to the pair classes

`OrdinaryOrbits` records the two maps onto the same pair classes,
the equivalences of their fibres with the indicated orbits, the two
Weyl ratios and the identifications of the individual weights with
the global coefficients and \(i\) for the matrix endoscopic data in
`OrdinaryLeviWeights`. In particular the centre orders, outer groups
and descent of the kernel ratio enter through those data.

Use two coefficient systems with `Inputs`, matching transfers and
`NormalizedTests` in the source system. Take solutions of the two
recursions and a relation of settings and transports satisfying
`CompatibleChoices`. Fix either the orbital or the elliptic range.
`OrdinaryOrbits.Rows` assigns a quasi-split source setting, a stable
domain and local values to each left label, and a target setting and
stable basis labels to each right label. `Coefficients` identifies
the right coefficients with target residual coordinates.

For **each** left and right label in the same class require a related
transport and an injection \(m\) of the source domain into the right
indices. Its labels agree with transport on the extended bases. If
the basis scale at \(d\) is \(a_d\), the right value at \(m(d)\) is
\(a_d\) times the left value at \(d\). Outside the image either the
coefficient or the value vanishes. The §7 transport law puts that
same factor on the target coefficient to recover the source
coefficient, so the products agree. Finite support of each left row
then gives `Supported` on the right and the common class values
required by `LeviExtensionSum.PairClasses`.

The statement leaves the identification of the settings, domains
and local test normalizations in the two applications as inputs.
The last assertion applies to the preceding rows when identified
with `Rows.term` in the corresponding range. It does not require an
equality of the stable sums as an input.

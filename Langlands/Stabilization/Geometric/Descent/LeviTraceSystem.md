# Noninvariant expansions paired over the Levis

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 18–20, derives (2.1) by comparing the expansions of $J$ for the two
groups. The expansion is the $V=S$ case of *A stable trace formula I.
General expansions*, §2, pp. 32–34, in particular (2.10). The full
Levi contributes the invariant elliptic form. The other terms use
noninvariant weighted orbital integrals.

## Groups and coordinates

A `CentralTracePair` at $S$ contains global $K$-groups $H,G$ over a
number field and a central extension $q:H\to G$ by an induced torus.
The upper central torus is the pullback of the lower one on each
component. The upper automorphic character is the pullback along the
specified torus map. The map on tests is required to be pullback on
the height domains under the localized component maps. The
`BasisTransport` identifies normalized distribution bases. The
coefficient families and original linear forms $J,J'$ are supplied.
For the application to (2.1), $H$ is the $z$-extension. The comparison
of noninvariant expansions does not use simple connectedness.

`Extraction` requires local finiteness of both invariant block families,
the Weyl tuple condition and elliptic variation downstairs, support of
both ordinary elliptic inputs on admissible indices, and reflection of
admissibility of ordinary labels. `extract` applies the separation
criterion of `BasisTransport.compare` to an invariant form identity.
At inadmissible indices both coefficients are zero by the support and
reflection conditions. Hence the resulting equality holds on the whole
ordinary basis, as needed for reindexing the proper sums.

## Proper terms

`LeviTraceSystem` indexes pairs with a finite list of proper terms at
each pair and a specified next pair for each term. `TraceLevi` supplies
the two global Levi embeddings in a commuting square, the common central
data on each side, strict decrease of the derived dimensions, the two
Weyl actions and the weighted orbital integrals. The two group
isomorphisms identify the ambient Weyl groups and the kernels giving
the Levi Weyl groups. Their cardinalities give the same ratio
$|W_0^M|/|W_0^G|$. `TraceLevi.compare` uses this identity and the
ordinary basis bijection to compare a proper summand given coefficient
equality for the smaller pair and equality of the weighted integrals.
`dim_lt` verifies strict decrease of the induction parameter on every
such step.

## Analytic inputs

The following predicates specify separate hypotheses on the supplied
linear forms and the chosen lists of proper Levis.

* `Expansions` requires the two noninvariant expansions at each pair on
  all admissible tests, with finite support of each evaluated inner sum.
  The full-group term has Weyl ratio one. The proper sums range over
  the full ordinary bases with the elliptic coefficients.
* `KernelIdentity` compares the original $J$ on each admissible test
  with $J'$ on its pullback.
* `WeightedIdentity` compares every proper weighted orbital integral
  with the one on the transported Levi label and pulled back test.

The module does not construct the analytic distributions, identify a
complete Levi list for a particular group or establish these analytic
hypotheses. `InvariantIdentity` is the equality of the full-group terms
to be deduced by cancellation.

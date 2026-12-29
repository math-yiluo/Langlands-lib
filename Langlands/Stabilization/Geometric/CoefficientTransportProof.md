# Proof of transport in the geometric recursion

`coefficientTransport` proves `CoefficientTransportStatement`. The
argument follows the two proper sums and the restriction to the stable
indices of James Arthur, *A stable trace formula I. General expansions*,
§7, pp. 92–97, (7.1)–(7.6), with the changes of tests, normalizations
and invariant data specified by the comparison hypotheses.

Induct on twice the derived dimension of the first group plus one
when it is not quasi-split. `coefficientInduction` gives the strict
decrease at every proper auxiliary group and the support bounds for
both solutions. No rank comparison between the two systems is needed.

Fix a proper representative and a stable index $d$ on its auxiliary
group. The smaller comparison gives the first residual coordinate as
$s_d$ times the second. The solution equations restrict these values
to stable indices and, in the elliptic range, put zero on both sides
when admissibility fails. Conversely, evaluation of the second basis
vector on the matching auxiliary test is $s_d$ times the first
evaluation. Indeed, the difference from the transported test is in
the stable kernel and the pullback has exactly this normalization.
Thus the products of coefficients and evaluations agree. Reindex
the stable sums by the restricted bijection, then reindex the proper
representatives with their equal weights. `properExpansion` identifies
the resulting sums with the proper distributions on the two source
tests.

Pull the second family of proper distributions back part by part.
Its nonzero parts are contained in the preimage of a locally finite
set. The difference from the first family is supported in the union
of two locally finite sets. The sum of this difference vanishes on
every test by the preceding calculation. Apply `localization` with
orbital variation from `testMultipliers` and Weyl constancy to get
equality on each part. This uses the full test space even for the
proper sum formed with the elliptic coefficients.

Subtract from the identified invariant inputs. Comparing the two
coordinate maps on each second basis vector proves the scaling law
for every residual coordinate. The quasi-split condition agrees on
the two sides, so adding the distinguished contribution where it
occurs gives equality of the endoscopic distributions under pullback.
At identity transport the scale is one and the invariant coordinate
map is injective in both directions. This gives the two equalities
of coefficient families at the common source.

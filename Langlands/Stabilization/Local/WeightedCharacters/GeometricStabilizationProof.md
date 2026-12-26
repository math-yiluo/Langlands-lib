# Proof of geometric to spectral stabilization

`geometricStabilization` proves `GeometricStabilizationStatement`, the
induction argument of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.4.5(i), pp. 1195–1196, on the induction family of
the module `GeometricStabilization`. Besides that statement module it
imports `TraceTransferProof`, which proves `TraceTransferStatement`
(formula (1) of X.4.5), and `EndoscopicComparisonProof`, which proves
`EndoscopicComparisonStatement` (X.4.3–4.4).

## The two expansions

* `SpectralComparison.endoscopic_sum` starts from the regrouping of the
  endoscopic compact character in the second clause of
  `endoscopicComparison`, applied to the field `expands`. For each Levi
  $L$ of the interval and each translate $t$ over it, the first clause of
  `traceTransfer` (from `comparison` and geometric stabilization) gives
  equality of the stable projections of the endoscopic compact theta and of
  the lifted argument $x_L$. Together with the field `stable` this is the
  hypothesis `Compatible` of `ComparisonMaps.compatible_apply`, which
  replaces the former by the latter under the invariant stable character.
  The resulting double sum is $\sum_L$ `endoscopic l`.
* `SpectralComparison.compact_sum` is `ordinary_sum` (module
  `EndoscopicComparisonProof`) applied to the ordinary recursion `recursion`
  and the compact recursions `recθ` of the underlying `LocalComparison`.

## Equivalence at the top

`SpectralComparison.compact_iff` rewrites both compact characters by the two
expansions and subtracts the sums termwise. By hypothesis every term with
$L\ne G$ vanishes, so the difference of the compact characters is the
difference `endoscopic ⊤ - ordinary ⊤`, and the equivalence holds in both
directions.

## Compact descent

`SpectralComparison.Reduction.compact_eq` rewrites the two compact
characters by the fields `transferred` and `original` of the `Reduction`.
On every height fibre the second clause of `traceTransfer` identifies the
endoscopic and ordinary contour coefficients pointwise, under the
geometric hypotheses `Reduction.Stabilized` of the inducing data.
Congruence of the integrals and of the outer finite weighted sums gives
equality of the compact characters.

## Levi induction

`LeviComparisons.invariant_eq` proves `endoscopic ⊤ = ordinary ⊤` at every
index by well-founded induction on `rank`. For a proper Levi $l$, the field
`lower` gives an index of smaller rank whose top terms equal the two
summands at $l$, so the induction hypothesis gives equality of all proper
summands. `compact_eq` gives equality of the compact characters, and the
forward direction of `compact_iff` gives equality at the top.

## Assembly

`geometricStabilization` collects the four conclusions on a single
`SpectralComparison` and applies `invariant_eq` at each index of a
`LeviComparisons` family. For a representative $f$ of the compact class,
the diagonal clause of `compactComparison` (module
`CompactComparisonProof`) identifies $x_G={}^c\theta_G^G([f])$ with the
class of the inclusion of $f$ in the almost compact quotient. Rewriting by
this identity turns the top equality into the claimed equality on the
original test.

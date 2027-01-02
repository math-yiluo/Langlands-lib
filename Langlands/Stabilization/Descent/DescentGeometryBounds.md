# Dimension hypotheses for a realized row

`DescentGeometryBoundsStatement` joins the geometric inputs to the
component comparison in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.6.1–2, pp. 375–382. Vol. 2, VII.3.3,
p. 790, uses the particular triplets over a number field and describes
the exceptional parameter classes. In the order of VII.5.2 (1),
pp. 815–816, the first group of the triple corresponds to
$\bar H_{\rm SC}$ and the second to $G'_{\epsilon,{\rm SC}}$.

Fix a number field, places, an input `A`, parameters `P`, a source pair
`p` and a triple `T`. The row `W : DescentGeometry.Row P p T` must be
realized. The statement applies to this very triple and source pair.
It takes the following geometric and classification results as hypotheses.

* `NonstandardProfilesStatement` gives the profile of the multipliers on
  a component indexed by a simple vertex of the second group.
  `DescentCyclesStatement` gives a valid cycle for a positive-cost
  profile. `DescentFitsStatement` relates that profile to the host and
  number of copies of the cycle's reduction.
* `ParticularHostStatement` gives positive dimension in the particular
  case. `ParticularCentreStatement` supplies the full centre condition
  on the model of the row. `ParticularFoldingStatement` identifies the
  folding of a saturated reduction on a particular triplet.
* `DescentSourceMarkingStatement` uses the fit and centre results along
  with `DescentSourceNormStatement` and `DescentSourceTransportStatement`.
  It gives the marking of `p` at saturation on a particular triplet.

The first conclusion is `DescentRank.Weak T A.X.dimSC`. The second,
under `A.X.Particular`, is positive dimension together with
`DescentStrict.Geometry P p T`. Zero-cost components need no cycle.
For the others the same reduction supplies the fit, the dimension
budget and, in the particular case, the consequences of saturation.
The statement assumes neither a bound on `inductionBound T` nor a
choice of reductions satisfying the desired fits for this row.

These conclusions separate the two non-inner ranges of VI.5.8,
pp. 703–704. The weak input allows equality in the general case. In
the particular case `Geometry` permits the strict comparison away from
maximal rows. The distinction enters VII.5.9 (1), pp. 830–831, and
VII.9.7, pp. 931–932. Construction of realized rows, identification of
the maximal endoscopic datum and subtraction of its contribution are
separate from this implication.

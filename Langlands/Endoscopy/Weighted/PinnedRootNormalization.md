# Absolute comparison from reference root subgroups

This is a sufficient condition for the step from (5) to (6) on pp. 154–155 of Waldspurger §5.4. It combines the absolute product of Mœglin–Waldspurger I.6.3 (13), p. 164, with the type three correction of Errata §2 on a positioned matching diagram. The proof of the criterion uses the reference action calculation of `LeviRootInertia`.

## Data and scope

`RootCalibration` specifies a wall presentation of one matched pinning and the root subgroup tests on that presentation. This includes the comparison of pairings under enlargement and the logarithmic pairing, the Weil projection, inversion lengths of the absolute words, the geometric point and the action on generators. These are hypotheses. The construction does not supply such a presentation for every matching.

In `PositionedDiagram.Matching` fix a refinement, twist, pinned chart with root conditions, a torus placement, ambient derived cover, Levi matching and source parameter. `PinningWords` uses the cover of this source parameter. The root calibration is on the pinning obtained by restriction to the covering Levi. For the absolute comparison the full torus in the given `LeviData` must agree with the one from this matching. This equality holds by construction for `Matching.leviData`. The hypotheses include `HyperspecialLifts`, the root norms, and the character restriction for the weight.

## Calculation

`root_relative` applies the inertia calculation on the smaller Levi and the equality of relative constants under pinning restriction. `root_scalar` then uses the two normalized lifts via `scalar_relative`. It gives $\kappa_y=1$ before a rational class or a refining representative is specified.

`root_comparison` substitutes this value into `compare_phi` and `corrected_compare`. The first equality uses the absolute group factor at the rational product. The second uses the corrected product with the compensating product of doubled-root characters evaluated at two. The Lie value is nonzero on the represented class, so the corrected product alone gives the same comparison exactly when that compensating product is one. In particular this holds for `UnramifiedDoubled` by `MatchedRoots.typeThree_eq_one`, which uses odd residue characteristic.

`lie_argument` unfolds the same index used in the weight. The representative chosen by `scOrbitTransporter` acts inversely on the projected Lie point, precisely the `scOrbitPoint` of `CommonRefinement.point_eq` for that index.

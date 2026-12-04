# Vanishing cycles of the constant Fourier input at infinity

`infiniteFourierUnitVanishing_of_torsion` proves `InfiniteFourierUnitVanishingStatement`
from universal torsion local acyclicity, its transport by retracts and source
open immersions, `LocallyAcyclicNearbyVanishingStatement` and
`InfiniteKernelIntegralModelStatement`. The conclusion is the vanishing of the
pro-étale vanishing cycles for the constant input on `A`, restricted to
`A × s̄_∞'`.

## Proof

1. Pull the integral model from `A × D'` to the affine subchart `X₁` of the
   chart at `∞'`. Derived pullback preserves derived completeness there and
   commutes with derived extension of scalars. The reduction of the pulled-back
   model corresponds to `ν^*` of the inverse image of the torsion kernel in
   degree zero.
2. Apply `LocallyAcyclicNearbyVanishingStatement` to the top open of the
   strict special fibre of `X₁`. Local acyclicity and the vanishing of the input
   stalks follow from `InfiniteAffineSubchartAcyclicity`. The resulting zero
   nearby cycles at the residue-field level imply zero nearby cycles of the
   rationalized model by `isZero_restrict_chartNearbyCycles_padicAlgCl_of_residueField`.
   The top open is isomorphic to the special fibre, giving vanishing on that
   fibre in `isZero_chartNearbyCycles_infiniteAffineUnitKernel`.
3. Use the pullback square of the affine subchart and commutation of pullback
   and nearby cycles with shifts to pass from the unshifted model to the shifted
   chart kernel. Special restriction of the chart kernel is zero by
   `isZero_infiniteFourierChartKernel_special`, and the two pullback squares
   for the strict chart and its special fibre identify its pullback with the
   source of specialization on `X₁`. Both sides of the specialization map are
   zero, so it is an isomorphism.
4. `isZero_upperStar_vanishingCycles_iff` transfers the specialization isomorphism
   to vanishing on the open of the full special fibre.
   `infiniteFourierLisseSpecialOpen_top` identifies that open with `A × s̄_∞'`.

The argument implements the constant input case of the use of local acyclicity
in Laumon 1987, Proposition (2.3.3.1)(i), printed p. 161, with torsion local
acyclicity as in Katz–Laumon 1985, Théorème (2.4.4), p. 376 of Publ. Math. IHÉS 62.

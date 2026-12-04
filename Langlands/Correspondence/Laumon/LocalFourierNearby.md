# Local Fourier stalks computed by nearby cycles

Laumon (1987), Définition (2.4.2.3), printed p. 163, defines the local
Fourier transforms as degree-one vanishing cycles of the unshifted kernels at
the pair of closed points. For each of the three kernels the special stalk at
that point vanishes, so the specialization triangle identifies the vanishing
stalk with the nearby stalk. This module records that comparison for the
kernels of `LocalFourier` and every compatible system of vanishing-cycle maps.

Laumon uses this identification explicitly for the target `∞'`. The proof of
Proposition (2.3.3.1), printed p. 161, identifies `RΨ` with `RΦ` there
because the kernel vanishes on the special fibre over `∞'`. The proof of
Proposition (2.5.3.1), printed pp. 166–167, deduces the vanishing of
`F^(∞,∞')` for a nontrivial Kummer character from Lemme (2.5.3.2), a
statement about nearby cycles. For the target `0'` that proof instead
computes `F^(∞,0')` by the global vanishing-cycle comparison of Proposition
(2.3.2.1), printed p. 160, and Lemme (2.4.2.1)(ii), printed p. 162. At
`(∞,0')` the description by nearby cycles of the local kernel follows from
the vanishing of its special stalk alone.

`isZero_localFourierKernel_pointStalk_of_disjoint` concerns a point `y` of
the strict special fibre, with values in any commutative ring, whose image
in the product of end traits misses the open of definition of the phase.
For such `y`, the pullback of the strict special restriction of the kernel
vanishes. The proof is that of `isZero_localFourierKernel_specialStalk` with
the point left general: derived pullback kills an extension by zero along an
open immersion whose image is disjoint from the point. The lift
`localFourierStrictPoint` of the pair of closed points factors through the
rational closed pair. `disjoint_range_localFourierInclusion_strictPoint`
deduces the disjointness from `disjoint_range_localFourierInclusion_closedPoint`.

`localFourierTriangle` is the chosen specialization triangle of the strict
pullback of the kernel. `localFourierNearbyStalk` is the degree-one stalk
cohomology at `localFourierStrictPoint` of its second vertex, which is the
nearby-cycles complex. `localFourierNearbyStalkAction` is the
`rationalPointStalkAction` of the canonical nearby action
`nearbyCyclesTriangleAction`. `isIso_localFourierStrictPoint_mor₂` shows
that the second arrow of the triangle is invertible at this point.
`localFourierNearbyComparisonIso` is the resulting isomorphism from the
nearby stalk to `localFourierStalk`.

For every `LocalFourierSystem`, `localFourierNearbyComparisonIso_equivariant`
shows that this isomorphism intertwines the canonical nearby action with
`localFourierStalkAction`. Equivariance of the system makes its action
compatible with the specialization triangle. The square of
`nearbyToVanishing_semilinear_of_isAction` and the point-stalk naturality of
`VanishingStalkActionComparison` then give the cohomology square for each
element of the arithmetic Galois group.

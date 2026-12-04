# Nearby-stalk vanishing at the two tame infinities

This module completes the argument of Laumon 1987, (2.5.3.1)–(2.5.3.2), printed pp. 165–167,
for `TameFourierInfinityNearbyVanishingStatement`. It proves the vanishing at the target origin
outright. It reduces the vanishing at the source origin to vanishing at infinity over the lisse
locus, `InfiniteFourierLisseVanishingStatement`.

`arithmeticNearbyStalkOpenRestrictionIso` is a general comparison for an open immersion `j` of
charts over a trait. The arithmetic nearby stalk of a complex at a geometric special point of the
open is the nearby stalk of the restricted complex at the same point. This is the exchange
of nearby cycles with an open immersion: the generic square of `j` is Cartesian, and the
pullback exchange of an open immersion is an isomorphism.

## Vanishing off the source origin

Let `w` be a geometric point of the strict special fibre of the punctured tame chart `t ≠ 0`.
Its image in the compactified Fourier chart at infinity lies over the punctured affine source
line (`tameInfinityPuncturedSpecialMap_mem_lisseOpen`). The input `tameInfinitySourceInput` has
lisse cohomology sheaves there (`isAdicLisseSheaf_tameInfinitySourceInput`). So
`InfiniteFourierLisseVanishingStatement` kills the vanishing cycles of
`infiniteFourierChartKernel` at this image. The restriction of this kernel to the special fibre
is zero (`isZero_infiniteFourierChartKernel_special`). Hence its nearby stalk is isomorphic to its
vanishing stalk and also vanishes.

The punctured chart is an open subchart of both the compactified chart and the tame chart.
Open restriction identifies the nearby stalk of the kernel at infinity at the image of `w` with
the nearby stalk of its restriction at `w`. Nearby cycles of the punctured chart depend only on
the inverse image of the complex to the geometric generic fibre. There the restricted kernel at
infinity is the shift by one of the restricted tame kernel
(`nonempty_tameInfinityPuncturedGeometricKernelIso`). The nearby-cycles functor commutes with the
shift, and cancelling the shift shows that the nearby stalk of the restricted tame kernel at `w`
vanishes. A second open restriction gives the vanishing for the tame kernel itself.

`tameInfinityKernelOffOriginVanishing_of_lisseVanishing` concludes
`TameInfinityKernelOffOriginVanishing` from `InfiniteFourierLisseVanishingStatement`. Every
geometric point of the strict special chart away from the origin lifts to the punctured chart
(`tameInfinityPuncturedSpecialPoint`).

## The two origins

`tameInfinityGenericNearbyStalkVanishing` is the first conjunct of
`TameFourierInfinityNearbyVanishingStatement`, the vanishing at the target origin. It applies
`tameFourierGenericNearbyVanishingReduction` to two proved inputs: the generic direct-image
formula `tameFourierGenericDirectImage` and the constant-family specialization
`affineLineConstantFamilySpecialization`. The latter is the specialization form of local
acyclicity from SGA 4½, *Th. finitude*, Corollary 2.16, printed p. 243.

`TameFourierInfinityNearbyVanishingReductionStatement` asserts that
`InfiniteFourierLisseVanishingStatement` implies `TameFourierInfinityNearbyVanishingStatement`,
and `tameFourierInfinityNearbyVanishingReduction` proves it. The isolated-summand lemma
`IsolatedNearbyCyclesSummandStatement` follows from `isolatedNearbyCyclesSummandReduction`
applied to three proved inputs: proper exchange for adic vanishing cycles
(`vanishingCyclesAdicProperExchange`), bounded constructibility of strict nearby cycles
(`strictNearbyCyclesBoundedConstructible`), and the splitting at an isolated support point
(`isolatedSupportCounitSplit`). With the target-origin vanishing and the off-origin vanishing,
`isZero_tameInfinitySourceStalk_of_vanishing` gives the vanishing at the source origin. This
transfer is Laumon's Lemme (2.5.3.2), printed pp. 166–167.

The isolated-summand input is `isolatedNearbyCyclesSummand`. [Isolated nearby-cycle summands](IsolatedNearbyCyclesProof.md)

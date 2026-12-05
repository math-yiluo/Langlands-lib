# Unitary depths at the Chevalley point of a simple-root fiber

The unadjusted Chevalley point is the restriction of the normalized split
Chevalley origin. This is the point of Construction 6.1.17 in Kaletha and
Prasad, *Bruhat–Tits Theory: A New Approach* (2023), pp. 206–207. At the
pinning selected by a generic cocharacter, the unitary coordinates for a
multipliable simple relative root have depth \(\omega(y)/2\) on a parameter
with second coordinate \(y\). This depth is the input to the unitary
calculation in Fact 6.5.1, p. 228.

`SimpleRootFiber.exists_fiberSU3Coordinates_weyl_smul_splitChevalleyOrigin`
extends the unitary Weyl element to the splitting field. Its
special-linear matrix is the antidiagonal matrix `SplitPinning.gramSL3`.
The extension formula sends it to the product of those matrices under the
normalized homomorphisms for the oriented adjacent pairs. Each factor fixes
the pinned split origin. Transport across the pinning isomorphism gives the
equality for the split torus over the extension field.

`AlgebraicSU3RootCoordinates.val_positive_chevalleyPoint_of_split_fixed`
applies equivariance of torus-and-field restriction to descend the
fixed-point equality to the relative apartment.
`GaloisCompatiblePinningData.centralizerDatum` uses the supplied closed
torus of the pinning as the centralizer representative. Its restriction
evaluation is bijective by the centralizer valuation comparison, which
allows the compatible centralizer valuation to be computed on this torus.
The rank-one opposite-factor calculation at the fixed point then gives the
depth of the positive root coordinate. The prolonged henselian valuation
is norm-calibrated over the base field and invariant under the quadratic
involution, as required by that calculation.

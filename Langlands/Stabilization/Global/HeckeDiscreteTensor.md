# Local factor data for the ordinary discrete expansion

In §3.5, p. 161, of *The Endoscopic Classification of Representations*,
Arthur uses the finite product of the local representations and the test
extended by the unit at the remaining places in (3.5.9).
`HeckeDiscreteTensorStatement` gives two derived criteria for the
`TensorModel` used to factor the integrated traces on these products.
It assumes `HeckeOutsideHaarStatement`, `HeckeSphericalTensorStatement`,
`HeckePureTensorsStatement` and `HeckeSphericalCopyStatement`.

## From local factors to product bases

Consider a localization of a positive expansion with regular indices in
`Type`. For the chosen compact coordinates $C$, `LocalProducts` requires
that the local point identifications be continuous in both directions,
with Hausdorff, locally compact, second countable target groups. It tests
`HaarData.Calibrated` once per datum in the finite set, using the product
of the scales in the local pullback formulas. Each active label must
have unitary displayed actions and a nonzero continuous multilinear
intertwiner into the global outside fixed space. `insertLabel` uses the
coordinate equality of the label to transport each local group element
before applying the inverse point map and inserting the displayed tuple.

`SphericalSupport` requires `CentralUnits` at each datum, and on active
labels a trivial central subgroup, global unitarity and a spherical
character for the outside level. Every index over a datum in the finite
set with a nonzero outside fixed vector must be active. Under these two
hypotheses the first conclusion is a `TensorModel` with coordinates
exactly $C$. The spherical tensor criterion supplies total normalized
tensors. Calibration then gives a product basis with the correct Haar
scalar, and the support condition accounts for inactive indices.

## The ordinary discrete case

For the expansion `HeckeSystem.SimpleFamily.expansion`, `VisibleLabels`
requires `HeckeDiscrete.Covers` on the specified transferred class fibres,
admissible levels agreeing with the stages off the displayed set for
simple data in the finite set, and `CentralUnits` there for the remaining
data. For indices over this finite set it requires activity exactly when
the ordinary isotypic part is visible at the finite level. This implies
`SphericalSupport` for any realizing models. Here the central subgroups
on simple data are trivial by `HeckeDiscrete.central`, and the spherical
character and visibility comparison come from the realized discrete copy.
Specializing the first conclusion to this expansion still requires the
local occurrence and measure hypotheses in `LocalProducts`.

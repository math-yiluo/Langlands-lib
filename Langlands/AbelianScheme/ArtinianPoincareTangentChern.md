# First Chern tangent evaluation of the actual Poincaré bundle

For an abelian scheme over a field, the chosen Poincaré family gives a line
bundle on the slice product of the scheme and its dual. A tangent vector at
the dual origin gives a point over the dual numbers. The map from the
dual-number thickening of the original scheme into the product has this
point in the dual factor and the projection in the original factor.
Compatibility of line-bundle pullback with composition identifies the
resulting line bundle with `dualTangentPoincareBundle`. The latter restricts
trivially to the zero section by its defining deformation class.

Use compatible affine charts and a trivialization of the Poincaré bundle
on the product charts. On the original scheme, the tangent evaluation of the
overlap logarithmic differentials gives the function cocycle of the
normalized pulled-back transitions. The class of this cocycle is the
image of the original tangent vector under `dualTangentStructureH1Equiv`.
This is the Čech tangent calculation for the Poincaré first Chern pairing.

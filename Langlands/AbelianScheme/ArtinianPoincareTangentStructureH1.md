# The dual tangent comparison in the degree-one Hodge sequence

For an abelian scheme over a field and a finite affine cover,
`dualTangentStructureH1Equiv` identifies the tangent space at the origin of the
chosen dual with the function Čech cohomology in its degree-one Hodge sequence.
It uses the Poincaré tangent comparison on the ordered version of that cover
and the inverse of `structureH1Equiv`.

On a tangent vector with normalized frames of its Poincaré pullback, the
result is the function class of the first-order coefficients of the actual
transitions. Apply `structureH1Equiv` and use the normalized-frame formula for
the tangent comparison. `functionCocycleClass_structureCocycleOfAllPairs`
identifies the all-pairs class with the function class of the same sections
in the de Rham cochain coordinates.

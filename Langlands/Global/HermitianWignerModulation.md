# Quadratic modulation of Hermitian Wigner tests

For a simple finite-dimensional rational algebra, `frameModulationParameter`
represents a linear functional on symmetric elements after scalar extension.
Expand in a rational symmetric basis, using as coefficients the functional
on the extended trace-dual basis. The representation identity follows by
applying the functional to `traceLevelLift_of_symmetric`. For the extension
of a rational functional, the parameter is the extension of a single
`rationalModulationParameter` at both sets of places.

The split character uses cycles at infinity. Its real functional $u$
corresponds to angular parameter $2\pi u$ in `adelicFrameModulation`.
The polar shift `frameModulationShift` acts by right multiplication in each
triple by the corresponding symmetric parameter. Expanding the quadratic
value of $z-x$ using `frameTraceValue_add` and the symmetry of the two
levels gives `frameModulationCharacter_sub`.

`phaseWigner_modulation` now follows from `phaseWigner_quadratic`. The
frequency argument is translated by the negative of the polar shift of
the position. To transport decay, use the operator norm of the inverse
real shear and the compact image under the inverse finite shear. Since
the character is continuous with norm one, the box bound also persists.
`IsFrameWignerTest.modulation` expresses this stability for arbitrary
angular and finite parameters. These formulas derive the modulation law
for the test space from `HermitianWignerBounds`.

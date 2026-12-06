# Extending bounded actions from the determinant-one product

The character `harrisScalarPowerCharacter` sends a tuple of scalar circle
elements to the product of their integer powers. It is continuous and has
unit modulus.

If a bounded action on the determinant-one product has the character's
values on the scalar roots of unity, the action extends uniquely to the
Harris group with the prescribed character on the circles. Scalar
multiplication commutes with the determinant-one action, so the kernel
criterion for the product cover gives existence. Its restriction to the
two factors is the original action and the scalar character.

For a differentiated determinant-one action on a submodule of the Hilbert
space, the full orbit derivative is `extendHarrisTracelessLieAction` with
the integer exponents as its place scalars. The proof uses
`hasDerivAt_harrisTraceCircleCurve_power` for the scalar derivative,
the prescribed derivative on the traceless projection, and
`hasDerivAt_harrisUnitaryExpCurve_of_cover` to add the two.

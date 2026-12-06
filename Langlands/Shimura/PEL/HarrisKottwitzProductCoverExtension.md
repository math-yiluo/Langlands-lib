# Extending bounded actions from the determinant-one product

Throughout, the place set `I` is finite. The character
`harrisScalarPowerCharacter` sends a tuple of scalar circle elements to the
product of their integer powers. It is continuous and has unit modulus.

Let `V` be a complex normed space. The group `HarrisUnitaryGroup n I d`,
the product over the places of the signature unitary groups, is the
multiplier-one subgroup of the real similitude group in signature
coordinates. It is the codomain of the product scalar cover. In this module
it acts on `V` by bounded complex-linear operators. Assume positive
dimension `0 < n`. Let the determinant-one product act on `V` by bounded
complex-linear operators. Suppose this action sends every determinant-one
scalar tuple of `n`-th roots of unity to multiplication by the value of the
power character on that tuple. Then there is a unique action of
`HarrisUnitaryGroup n I d` on `V` by bounded complex-linear operators whose
restriction to the determinant-one product is the given action and whose
value on the scalar circles is multiplication by the power character
(`existsUnique_extendHarrisDetOneProductAction`). Scalar multiplication
commutes with the determinant-one action, and agreement on the root tuples
kills the kernel of the product cover, so the kernel criterion gives
existence. Because `0 < n`, the product cover is surjective, so the two
restrictions determine the extension.

The derivative theorem `hasDerivAt_extendHarrisDetOneProductAction` takes an
action of `HarrisUnitaryGroup n I d` on `V` with two properties. Its
restriction to the determinant-one product is a given action, and it acts on
the scalar circles by multiplication by the power character. It also takes
a complex submodule of `V` and a complex Lie action of the product of the
special linear Lie algebras on that submodule. For every real traceless
direction and every vector of the submodule, the Lie action gives the
derivative at `t = 0` of the determinant-one orbit along the exponential
curve. Then for every real direction of the Harris unitary Lie algebra and
every vector of the submodule, the derivative at `t = 0` of the full orbit
along the Harris exponential curve is `extendHarrisTracelessLieAction` with
the integer exponents as its place scalars. The proof uses
`hasDerivAt_harrisTraceCircleCurve_power` for the scalar derivative,
the prescribed derivative on the traceless projection, and
`hasDerivAt_harrisUnitaryExpCurve_of_cover` to add the two.

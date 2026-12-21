# Primitive generators in the geometric Lie lattice

The goal is to meet the line condition `LocalLevi.Primitive` of
`Langlands.Endoscopy.Weighted.LocalLieFamily` for both ambient and Levi
simple root vectors. This module works before choosing the Levi. Its
`geometricLattice` and `Primitive` have the same formulas, with just the
ambient model $B$ as parameter. The following arguments derive the needed
rescaling from smoothness and the inertia action.

## Coordinates

Write $K=F^{\mathrm{sep}}$ and let $v$ be the normalized extension of the
additive valuation. By `IntegralModel.lieLattice_isLattice` the smooth
model gives a full lattice in the rational Lie algebra. Choose a basis
over the valuation ring of $F$, extend to $F$, and use
`Lie.finiteCoordinatesOfBasis` to pass to $K$. Naturality of the latter
construction makes the Galois action coordinatewise. Scalar extension on
pure tensors identifies the inverse coordinate map with the sum of the
geometric basis vectors times their coordinates.

`integralCoordinates` shows that the geometric lattice consists of vectors
whose coordinates have nonnegative value. In one direction expand each
rational lattice vector in the original basis. Its coefficients retain
nonnegative value in $K$, so the ultrametric inequality gives the assertion
for integral linear combinations. In the other direction the inverse
coordinate formula is itself such an integral linear combination.

## Rescaling

For a nonzero inertia-fixed vector, a coordinate with minimum value is
nonzero and lies in the inertia fixed field. By `fixedFieldValuesFromBase`
and `fixedFieldValuation_base` it has the same valuation as some $a\in F^\times$.
The logarithmic normalization preserves this equality. Multiplication by
$a^{-1}$ makes every coordinate integral and gives at least one of value
zero. A further scalar multiple is integral exactly when that scalar has
nonnegative value, as can be detected in this one coordinate.

`primitiveScaling` chooses a normalizing scalar as a function of the tuple
of coordinate values, with arbitrary choices on tuples for which the
normalization is impossible. Every Galois automorphism preserves the tuple,
so the choice agrees for conjugate vectors.

## Pinnings

`primitivePinning` uses an injective Galois-equivariant linear map to put
the simple vectors in the ambient Lie algebra. The character-lattice
identification and the unramified quotient force inertia to act trivially
on the root datum. Compatibility of the pinning therefore fixes each simple
vector under inertia and permutes them under the full Galois group. Each
image is nonzero, so the preceding normalization applies. Precomposing the
root-space trivializations with multiplication by these base scalars gives
the desired new pinning. Constancy on conjugate vectors and semilinearity
of the action give the same Galois permutation law for the new vectors.

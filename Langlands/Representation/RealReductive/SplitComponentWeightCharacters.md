# Weight determinants and character-square hulls

The weight determinants from [SplitComponentProduct](SplitComponentProduct.md)
are polynomial because the compressions are linear in the algebra element and
matrix determinants are finite sums of products of entries. On units commuting
with the weight element, the compression agrees with restriction to the
corresponding eigenspace. Restriction preserves composition and gives nonzero
determinants because restriction of the inverse gives the inverse on the same
space. The finite nonzero eigenspaces give a single finite product valid for
every algebra element. Separating positive and negative integer exponents clears
the denominators of the weight character squared.

The positive involution trace form is a real inner product for which left
multiplication by an element and by its involution are adjoints. On a weight
space they remain adjoints, so their determinants are equal. A commuting
element fixed by the involution acts by a symmetric operator on each weight
space. In an orthonormal eigenbasis its exponential has determinant equal to the
exponential of its trace. The integral weight decomposition then sums these
traces, each multiplied by the corresponding integer weight, to obtain
`weightCharacter_exp`.

The commutator equations are linear and the cleared character equations are
polynomial. Together with the equations for `H`, they cut out the
character-square hull among the units. The hull inherits the group operations
and the involution. If the exponential of a vector in the span lies in this
hull, its trace pairing with each weight is zero. Its pairing with itself is
then zero, and positivity of
the involution forces the vector to vanish.

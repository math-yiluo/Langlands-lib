# Surjective ascending character presentations of real standard modules

`RealAscendingSurjectiveQuotientStatement` takes a list of real standard
blocks whose total rank is \(r+1\). Its ascending character expansion has
an equivariant continuous linear map onto the entire genuine smooth
standard module in the derivative word topology. Every compact-finite
target vector also has a compact-finite preimage.

For a nonzero-weight rank-two block the smooth tail map is surjective by
its continuous right inverse. The inverse agrees with the algebraic
reciprocal multiplier on compact-finite vectors, supplying their
preimages. A character block uses the identity. For a zero-weight block,
the ascending expansion has the same scalar standard function space.
The smooth equivalences transport the identity on these functions to a
continuous map of genuine smooth carriers. This map preserves translations
and all compact derivative coordinates. Transporting the same scalar
function back supplies a preimage of every smooth vector, with compact
finiteness preserved by the same scalar identity.

List induction replaces the blocks in their given order. The rank of each
replacement list equals the rank of the original block, so the size
condition for the tail construction persists at each step. Surjectivity,
equivariance and the compact-finite lifting property are preserved under
composition. This strengthens the compact-finite preimage assertion of
`RealPrincipalSeriesSmoothQuotient` for the actual smooth standard models.

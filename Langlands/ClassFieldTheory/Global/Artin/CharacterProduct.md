# Characters of the global Artin product

For a finite abelian extension of number fields, `finiteFactors` and
`infiniteFactors` evaluate the chosen geometric local Artin maps on the
components of an idèle, indexed by `Langlands.Global.FinitePlace` and
`Langlands.Global.InfinitePlace`. The input uses the same restricted product
as the idelic Hilbert pairing. The values lie in the global Galois group.

`finiteFactors_support` uses NYLL's finite support theorem.
`character_product` pushes any homomorphism to a commutative monoid through
the ordinary infinite-place product and the finite-support product over
finite places, then applies `globalArtinMonoidHom_apply`.
`character_product_principal` uses `globalArtinMonoidHom_principalIdele`
from `GlobalArtinCompatibility`. In the Hilbert applications the character
includes inversion, which converts the geometric action to arithmetic.

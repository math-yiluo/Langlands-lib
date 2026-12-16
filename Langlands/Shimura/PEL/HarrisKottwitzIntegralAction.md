# Order action on a marked integral crystal

Let $m$ identify the rational abelian scheme of a new source with the old one and carry the integral crystal of the source onto the lattice defined by a crystal frame. Suppose the lattice satisfies `LatticeStability`.

`markedAction` is the prime-local action of the order on the source. Its rationalization is the conjugate of the original action by the marking. Indeed, `transport_order` converts lattice stability into integrality on the source crystal. `DieudonneRealization.exists_ofHom_of_rationalMap_integral` produces a map of the associated divisible groups. `pDivisibleGroupPrimeLocalReflection` then supplies a prime-local endomorphism. The uniqueness of such lifts, used by `orderActionOfPrimeLocal`, gives all the algebra laws.

For any prime-local lift of the normalized pullback polarization, `markedAction_rosati` deduces the Rosati identity from that of the original rational data. After rationalization, the identity follows from duality under conjugation, applied to the involution of the given order element. The involution squared is the identity. This is the order-action step in the lattice construction of Kottwitz, *Points on some Shimura varieties over finite fields*, §16, expressed using the two integrality results above.

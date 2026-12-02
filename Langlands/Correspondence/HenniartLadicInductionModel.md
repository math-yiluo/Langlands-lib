# Finite extensions of definition under restriction and induction

Suppose that an ℓ-adic representation has a basis in which all action matrices
have coefficients in a fixed finite extension of `ℚ_ℓ`.
`isLadicDefinedOverFiniteExtension_restrict` uses that basis for restriction
along a homomorphism.

`isLadicDefinedOverFiniteExtension_induce` proves the same property for induction
from a finite-index subgroup, using the same extension. The induced space is
identified with the space of tuples indexed by the right cosets, by evaluation
on the chosen representatives. The basis uses a copy of the original basis
in each coordinate. Under right translation by `g`, the new coordinate at `q`
is obtained by reading the original tuple at the right coset of `q.out * g`
and acting by the subgroup factor of `q.out * g`. Each induced matrix entry
is therefore zero or an entry of an original action matrix. The proof reindexes
the basis by `Fin` of the dimension as required by
`IsLadicDefinedOverFiniteExtension`.

`isLadicDefinedOverFiniteExtension_induceAlong` first restricts along the
inverse of the identification with the image, then induces from the image.
All three lemmas are algebraic. The proof uses the evaluation equivalence
`FiniteRepresentation.Induction.coordinates`.

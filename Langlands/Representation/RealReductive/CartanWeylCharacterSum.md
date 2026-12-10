# Finite character families for alternating Weyl expansions

`rhoCoverWeylCharacter` composes a continuous character with the lifted
normalizer homomorphism `rhoCoverWeylHom`. Its complex values agree with the
function-level translate by `rhoCoverWeylTranslate_eq`.

For a finite Cartan Weyl group, each term of an `IsWeylAlternatingExpansion`
with continuous seed has a continuous character obtained by translating
the seed by a normalizer representative. Put the scalar times the signature
at that character in a singly supported coefficient family. Adding these
families collects the terms with equal characters. Linearity of
`rhoCoverCharacterSum` then recovers the numerator on the regular points.

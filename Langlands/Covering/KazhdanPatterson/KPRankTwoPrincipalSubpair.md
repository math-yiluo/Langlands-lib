# Subrepresentations of matched rank-two principal series

`IsRankTwoPrincipalSubpair` records two embeddings. A genuine representation
embeds in the principal series induced from the covered torus datum $P$, and
an ordinary representation embeds in the principal series for the ordered
pair `P.rankTwoParameter`. Neither irreducibility nor a character identity is
part of this definition. It isolates the hypotheses needed to compare central
characters in the principal series part of the rank-two correspondence.

For an irreducible genuine subrepresentation, normalized Frobenius reciprocity
sends its embedding to a nonzero map out of its Borel Jacquet module. This
excludes quasicuspidality. On the ordinary side, a supercuspidal representation
has zero Borel coinvariants. The embedding induces a map on coinvariants,
and evaluation at the identity factors through these by `rankTwoBorelEvaluation`.
Applying this to translates forces every embedded function to vanish, contradicting
irreducibility of the source and injectivity.

Suppose the prescribed characters agree on scalar powers. For an irreducible
genuine member carrying the prescribed central character, `linear_scalar`
identifies this character with the one inherited from the induction. Its value
on scalar powers is the product of the two inducing characters, which acts on
the ordinary member. Conversely, `genuine_scalar` starts with an irreducible
ordinary member carrying the prescribed scalar character. Assuming the pairing
is skew with radical the group of $n$th powers and the prescribed genuine
character agrees with the coefficient character, `rankTwoAmbientCharacter_eq`
recovers it from the same product. The embedding then gives the desired action.

# Weak equivalence and singleton heads

These lemmas explain why a singleton covering segment in Zou's Proposition 3.16 gives the same linear lift as its sole member. A one-block product can change the covering representation by a determinant twist.

`IsKPCharacterLift.of_weak` writes the weak equivalence as an isomorphism after twisting by a character $χ$ of exponent dividing $n$ pulled back along the determinant and projection. The twist preserves irreducibility and admissibility. At the star of $x$ its value is $χ(\det(x^n))=1$, so twisting leaves the character identity unchanged. `of_equiv_left` then handles the isomorphism. The lemma `rankCast` transports this relation across equal ranks by eliminating the equality.

Under `KPProductCalculus`, the one-block product of an irreducible representation is weakly equivalent to it and therefore irreducible. Its irreducible head is isomorphic to that product by comparison with the identity quotient. For a segment of length one, the proof identifies its block shape with the one-block shape and its family of factors with the constant family at the member of index zero after rank transport. The one-block conclusion applies.

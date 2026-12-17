# Pullback of discrete summands of a block quotient

`quotientL2Pullback` is the complex linear isometric equivalence on square-integrable classes given by composition with a measure-preserving measurable equivalence. Its inverse uses the inverse equivalence. The two inverse identities and `quotientL2Pullback_intertwines` follow from composition of pullbacks. If a transformation on the target preserves its measure, its conjugate on the source preserves the measure obtained by mapping the target measure along the inverse equivalence.

For a left coset space with right-invariant measure, `blockQuotientL2Action` implements right translation on complex $L^2$. Given a group isomorphism and an equivariant measure-preserving equivalence between two such coset spaces, `blockQuotientL2Action_irreducible` proves that the image under pullback of a closed irreducible subrepresentation is again a closed irreducible subrepresentation. Surjectivity of the group isomorphism ensures that restricting the action along it preserves irreducibility. `IsIrreducibleSubrepresentation.map_linearIsometryEquiv` from `HilbertSumTransport` then applies to the intertwining pullback.

The general result is designed for the lower-rank and covered block quotients identified by `KPLeviBlockQuotient`. It assumes a given irreducible subspace and makes no discrete decomposition assertion.

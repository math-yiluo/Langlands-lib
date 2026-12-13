# From segment heads to Jacquet’s product theorem

`Langlands.Classification.localFieldSquareIntegrableProductTemperedReduction`
proves `LocalFieldSquareIntegrableProductTemperedReductionStatement`. The proof uses the first clause of `AllFieldBZ.SegmentHeadSquareIntegrableStatement`, irreducibility for pairwise unlinked heads, and preservation of temperedness. It works over arbitrary nonarchimedean local fields in the universes of the conclusion.

## Nonlinkage

The argument adapts `SquareIntegrableSegmentNonlinkageProof` to the segments and normalized products of `Langlands.AllFieldBZ`. Given an irreducible square-integrable representation, choose a Haar measure on the central quotient. Its unitary central character agrees with any prescribed scalar action on scalar matrices, by evaluating both on one nonzero vector. Thus every such action has norm one (`UnitScalars`).

Suppose two segments are linked. The union of their supports is the support of a third segment, so both bases are nonnegative integral twists of a common cuspidal class. Choose a representative of that class of rank $r$ and use the admissible Schur theorem to get its scalar character $\omega$.

For a segment of length $m$ starting at twist $a$, use the corresponding twist of this representative as the base of its increasing induction. The `productScalars` argument specializes the covariance calculation of `SegmentConstituentCentralCharacterProof` to the local-field package. The constant block scalar acts on the tensor product by the product of the characters. Its modulus is one, so normalized induction preserves that scalar action. The induced isomorphism for equivalent choices of representative, followed by the head quotient, transfers the action to the supplied head. Taking norms and summing the twist exponents gives

$$
  |\omega(z)|^m |z|^{r m (a+(m-1)/2)}=1.
$$

Evaluate both identities at a uniformizer. Taking logarithms and dividing by the positive lengths gives equal midpoints because the rank is positive and the logarithm of the uniformizer’s absolute value is nonzero. The segment starting later therefore fits inside the earlier segment. Shifting the member indices proves containment of supports, contradicting linkage.

## Assembly and temperedness

Each block has positive rank. Apply the classification clause to its representation using square-integrability with twist zero. `head_cast` eliminates the rank equality and transports the head across the resulting equivalence. Following `SquareIntegrableInductionIrreducibilityProof`, `segmentDatum` keeps the supplied factors in order. Equality of the vectors of block sizes identifies the two normalized products. In positive rank the unlinked-head hypothesis now gives irreducibility. For every block, `isTemperedModCenter_of_squareIntegrable` gives temperedness for every Haar measure. The preservation hypothesis gives the same conclusion for the product.

In rank zero, `SegmentProductOrderedAssembly.finrank_zeroDatum` gives dimension one, hence irreducibility. Smoothness and finite dimension imply admissibility. The group is trivial, so the trivial central character acts as required. The central quotient is a singleton with finite Haar measure, making every coefficient norm constant and in each required $L^{2+\varepsilon}$.

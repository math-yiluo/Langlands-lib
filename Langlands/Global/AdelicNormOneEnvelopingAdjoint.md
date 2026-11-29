# The actual enveloping adjoint on norm-one adelic pairings

`normOneEnvelopingAdjoint` proves `NormOneEnvelopingAdjointStatement`. Let the first automorphic form be tempered and the second have every logarithmically weighted `L²` moment on the norm-one quotient. Suppose the two forms transform by the same unitary split-central character. Each integrand obtained by differentiating the two factors by ambient enveloping operators is integrable. An operator on the first factor transfers to its Hermitian adjoint on the conjugated second factor.

`adelicEnvelopingAdjoint` specializes the conjugate-linear algebraic adjoint to the actual archimedean identity tangent Lie algebra. It acts on a product of real generators by reversing their order with the sign of the word length. It preserves the centre, yielding `adelicCenterAdjoint`.

The complex span of the real words contains scalars and all complexified generators, and is closed under multiplication by word concatenation. Enveloping algebra induction gives the whole algebra. `evaluate_adelicDirectionalWordEnveloping` identifies the action of these words with the genuine archimedean derivatives of the original forms. The compact-uniform weighted derivative bounds and `normOneAmbientWordAdjoint` give integrability and the signed reversal identity for words. Separate additivity and scalar multiplication extend integrability to two arbitrary operators. Conjugate linearity of the second slot and conjugate linearity of the adjoint extend the identity to complex combinations.

For the infinitesimal character argument using this pairing, see Delorme, *On the spectral theorem of Langlands*, §4.2, proof of (4.6).

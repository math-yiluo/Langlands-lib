# Relative induction in stages and the half modulus

`relativeLeviHalfModulus_stages` compares the character for a composite
refinement with the product of the two characters for its stages. The proof
computes the full modulus using `NestedInductionProof.leviModulus_flatten` at
each stage. The two inclusions of the fine Levi give the same matrix by
`nestedLeviCompatibility`, so the coarse modulus cancels. Applying the positive
square root and the complex character map gives the product of half moduli.

`twistedDistribution_relInductionStages` applies the relative induction-in-stages
equivalence to the induced representation and to its section twisting operator.
The equivalence evaluates the inner section at the identity, which the
entrywise Galois automorphism fixes. Equivariance identifies the two finite-rank
traces for every Schwartz–Bruhat test and the same Haar measure.

`twistedDistribution_relInduced_congr` transports a coefficient equivalence
through relative induction. After substituting the shape equality, the induced
equivalence applies the coefficient map to each section value. The assumed
commutation of the coefficient operators then gives commutation on sections.
`compLeviSigmaEquiv` keeps the underlying linear equivalence when pulling back
a coefficient along a homomorphism compatible with the two entrywise actions.

`twistedDistribution_relInductionStages_halfModulus` combines these
comparisons. It multiplies the two twists with `twist_twist` and identifies
their product with the pullback of the composite half modulus. The identity
linear map gives the coefficient equivalence after casting the final shape.
Both twisted coefficient operators act by the original linear map, so this
equivalence identifies the twisted distributions.

These identities account for the normalization and the twisting operator in
induction in stages in Rogawski's twisted Mackey formula, *Trace Paley–Wiener
theorem in the twisted case* (1988), Lemma 8.2, printed pp. 222–223.

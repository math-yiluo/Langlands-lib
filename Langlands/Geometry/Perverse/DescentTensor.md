# Weil realization and tensoring on the right

For a fixed bounded constructible arithmetic complex $K$, `WeightAmplification.realizationTensorRight` identifies the functor $M\mapsto R(M\otimes K)$ with the native constructible tensor $M\mapsto R(M)\otimes R(K)$, where $R$ is Weil realization. Naturality in $M$ allows this comparison to be used inside a Hom functor.

The argument transports `derivedDescentTensor` through the canonical comparison for the derived functor of a composite. Fix the second variable by evaluating bifunctorial naturality at a pair consisting of a morphism and an identity. Restrict the first variable to bounded constructible complexes and lift the comparison through the fully faithful inclusion of constructible Weil complexes.

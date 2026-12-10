# Signature factors of a unitary block group

The block adjoint of `UnitaryCentralizerProduct` acts by the signature
adjoint of each individual block. Apply the topological group isomorphism
`ContinuousMulEquiv.piUnits` at both levels of the product matrix algebra.
The defining equation \(u\,u^\dagger=1\) holds exactly when it holds in each
coordinate. Restricting the isomorphisms to these subgroups gives
`unitaryProductBlockFactorEquiv`, indexed by the pairs consisting of an
ambient factor and one of its eigenvalue blocks. Its matrix in a given
factor is the corresponding component of the original block matrix.

`unitaryBlockFactorProductMeasure` transports the finite product of the
factor measures through the inverse isomorphism. For sigma-finite factor
measures, the product and transport preserve left Haar measure and right
invariance under the respective hypotheses. The change of variables in
`unitaryBlockLieOrbitalIntegral_eq_factorProductIntegral` follows by
evaluating the block diagonal and the conjugating matrix separately in
each coordinate.

# Identifying both characters on the auxiliary diagram

Both character comparisons and uniqueness for the central twist use the same [torus correspondence](../TransferFactor/ToralRelativeStatements.md) supplied by the geometric datum.

`geometricDatum` proves [GeometricDatumStatement](GeometricDatum.md). Apply [the twisting character result](OmegaProof.md) to the local Weil projection. Uniqueness identifies the chosen `omega`, and the cohomology comparison replaces the parameter $a$ by the cocycle of the matrix conjugation formula. Evaluate [the auxiliary character result](LambdaProof.md) at the z-extension built from the auxiliary diagram. The two characterizations then give the first assertion together.

The inverse of the prime twisting character satisfies the renormalized condition, so uniqueness gives inversion. The auxiliary character inverts by the inversion assertion of the auxiliary character result. Multiplying the two identities gives inversion of the multiplier.

For another embedding, [simple transitivity](ZTwistProof.md) determines the central cocycle uniquely. Its character is unique by the correspondence on connected reductive groups. The auxiliary character changes by multiplication by its restriction to the kernel, and the source character is unaffected. Taking the inverse of the new auxiliary value produces the inverse restriction in the multiplier.

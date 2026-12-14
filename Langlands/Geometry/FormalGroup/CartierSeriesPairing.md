# The covector pairing from diagonal series

For an algebraically closed perfect field of characteristic $p$, assume primitive affine point reconstruction. Then `seriesPairing` identifies the module of primitive covectors on the Cartier dual with the Witt-linear dual valued in eventually zero field covectors. It is the inverse of `ComparisonPoints.comparison` for `seriesPoints`.

The norm and detection properties of the points imply injectivity. The finite-length argument of `CartierPairingReductionProof` applies by `dual_length_le`, using the perfect field coefficient isomorphism and the torsion embedding. This proves surjectivity for this particular comparison. Cancellation then gives the Frobenius and Verschiebung adjunctions and naturality from the corresponding identities of the points.

If $y$ and $z$ on the dual and double dual are killed by an iterate of Verschiebung, the same holds for their images under the pairing by the Verschiebung identity. Thus `seriesComparison_bidual` gives equality of the two evaluations after applying `primitiveBidual` to $z$ on the original side.

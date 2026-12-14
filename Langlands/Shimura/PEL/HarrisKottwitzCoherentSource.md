# A finite Dieudonné source compatible with evaluation

`VirtualDieudonne.primitiveSource` takes its realization, Frobenius and duality
comparisons, and the two cotangent assertions from the finite classification
constructed using `primitiveAffinePointReconstruction`. It works over a perfect
field of characteristic $p$ in universe zero.

For an algebraically closed field, `FiniteDieudonneModule.realization_coherentDual`
provides a choice of duality comparison compatible with Cartier evaluation.
The proof composes `coherentPairing` with the linear equivalence from
`WittCovector.perfectFieldCovector` to Witt fractions modulo integral Witt
vectors. The Frobenius identity of the equivalence and its inverse twist
transport the two adjunction formulas. Naturality follows by evaluation on
an arbitrary covector. For the bidual comparison the proof uses the actual
scheme map `schemeEvaluation` and its transposition identity for the finite
scheme pairing. Pulling back along this map brings the last equality to
`coherentPairing_bidual`.

`VirtualDieudonne.exists_coherentSource` applies this construction to the
primitive source. It asserts the existence of a coherent choice on that
realization, without identifying it with any previously chosen duality.

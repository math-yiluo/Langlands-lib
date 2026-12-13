# Reindexing and factoring the Jacquet root sum

The auxiliary trace `JacquetStar.traceSum` uses an arbitrary function on the linear Levi. It sums over tuples of roots of the individual block powers and divides by the product of their Weyl factors at those powers.

`sum_roots` identifies this index set with the ambient power fiber after translation when all ambient roots belong to the Levi. Block scalars commute with the tuple, so taking powers respects the indicated translation. Injectivity follows from the Levi embedding and surjectivity by undoing the translation of a Levi preimage.

`traceSum_external` converts the conditional sums in the individual root traces to finite sums on subtypes. Distributing the product of sums and applying multiplicativity of the coefficient character gives the tuple formula.

`compare` combines the bijection with a prescribed linear weighted character formula and the ratio identity. It takes the common scalar multiplier out of the sum. The Weyl factor at the translated power times the half modulus is the product of the original block factors by hypothesis. This product is nonzero by the ordinary Weyl differential theorem on regular elements, so cancellation gives the normalized covered value.

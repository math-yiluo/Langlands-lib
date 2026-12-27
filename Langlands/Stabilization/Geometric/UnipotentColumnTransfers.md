# Recovering restriction columns from matched tests

The original-place comparison in James Arthur, *A stable trace formula I*,
§10, pp. 139–140, uses compatibility of transfer with constant terms.
This construction gives a sufficient test criterion for the restriction
column identities of the product and flag sums. It uses the basis
transfer of §5 and the stable representatives of `UnipotentConstantTerms`.

`SourceGeometry.Transfers` asks for stable representatives at the
original places for one choice of matched tests and constant terms.
Every product above a mark and every flag above any extension of that
mark must represent the same target. A missing target represents zero.
For indices outside the embeddings, an original-place zero suffices.
Alternatively the product row can come from a ramified integral at the
new place, or the stable integral of the flag can vanish there.

`SourceGeometry.tests` collects the original tests admitting such
choices. `columns` assumes these tests span the test space. Evaluation
of the unrestricted vectors on each of these tests passes through the
same target by `OriginalFactor.Represents.eval_eq`. Linear extensionality
on the spanning set gives equality of vectors, hence of their columns.
For an omitted index, failure of the added-place alternative forces the
original factor to vanish on the whole spanning set, so the vector is
zero. The argument does not sum over the unrestricted source indices.

For an identity family, `stability` uses the tensor laws, stable
restriction and induction support. `testLaws` combines this on the
quasi-split auxiliaries with matching, identity preservation by toral
images, and stable span from the Hecke realization. Thus
`classes_of_transfers` derives the cofinite class hypothesis from
cofinite availability of the source geometry, spanning condition and
local extension classes. The existence of those data and matching on
the original cases remain hypotheses.

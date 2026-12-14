# The coefficient orbit over a multiplier factor

`MultiplierPresentation.fibreEquiv` partitions the coefficient indices according to the unique multiplier idempotent acting as one. Existence follows from the sum of those idempotents, and uniqueness follows by evaluating another idempotent at the selected factor. Each fibre is nonempty because the scalar map is injective.

Since scalars are fixed by conjugation, the index involution preserves the fibre and intertwines the field embeddings. `Fibre.eq_or_bar` proves transitivity on that fibre. The characteristic function of the conjugation orbit of one index is fixed, hence scalar. Its value one at the chosen index forces its multiplier coordinate to be one, so it equals one on the entire fibre.

`Fibre.extend` extends a coefficient tuple by zero. This permits restriction of the involution identity, and a fixed tuple extends to a fixed tuple of all coefficients. Reading its multiplier coordinate yields `Fibre.fixed`, identifying the invariant tuples with the image of the multiplier field.

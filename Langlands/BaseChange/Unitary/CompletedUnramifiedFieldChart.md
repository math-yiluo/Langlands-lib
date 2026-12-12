# Finite unramified field charts in the completed unramified field

A finite unramified extension embeds into the completed maximal unramified field with image the fixed field of the arithmetic Frobenius power of exponent equal to the extension degree. The chart keeps the restriction of arithmetic Frobenius and its order on the extension. The field map also extends the same completed embedding on the integers of the base, independently of the extension.

The proof uses `exists_arithmeticUnramified_algEquiv` to place the given extension in the separable closure. The uniqueness theorem `finiteUnramified_eq_of_finrank` identifies that image with the field supplied by `fixedPoints_arithmeticFrobenius_pow`. Transporting the field and integer embeddings along the identification gives equality of the valuations up to equivalence and hence the topological embedding. The cyclic generator and normalization on the base integers come from the same fixed-field construction.

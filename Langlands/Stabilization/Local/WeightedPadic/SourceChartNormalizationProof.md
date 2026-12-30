# Transporting source measures to a new parabolic chart

`sourceChartNormalization` proves `SourceChartNormalizationStatement`. The proof treats the two pieces of `SourceRestriction` that depend only on the embeddings first. It then establishes triviality on the new radical and normalizes the compact measure.

## Embeddings

With unchanged embeddings, `same` uses equality of the scheme inclusions to identify the homomorphisms on rational points. Equality of the twisted maps gives equality of the corresponding ambient regular points. This transports the existing measure-preserving equivalence of neutral centralizers and the character condition.

For composite embeddings, `nested` uses `LeviCoordinates.Nested.regular` and `Nested.upper`. Given a common regular point for the direct inclusion, these lemmas put its intermediate image in the correct regular sets for both successive inclusions. The two equivalences on neutral centralizers then compose, and so do their measure-preserving properties. The scheme identity on the Levi inclusions identifies this composite on points with the new chart homomorphism and also identifies the character restriction.

## Radical and compact factor

`trivialOnRadical` takes the invariant cocharacter defining the parabolic and identifies the chart radical with its dynamic unipotent points. Conjugation by successive powers of a cocharacter value contracts each such point to the identity. The complex value of the source character is constant along the sequence by commutativity and tends to one by continuity.

To use ordinary Iwasawa coordinates, `closedProduct` starts with the closed embedding of the twisted chart. It first applies the inverse of the radical automorphism at the twisted origin in the second input, and finally translates the output on the right by the inverse origin. The compatibility of the chart with the left action and the formula for moving a right factor past the origin identify the result with $(m,u)\mapsto i(m)u$.

`iwasawaFixedRadical` applies `IwasawaChart.exists_productHaar` to this embedding, the prescribed factorization and the normalization of the radical by the Levi. If the resulting radical measure is $c$ times the original one, uniqueness of Haar measure gives $c>0$. Multiplying the new compact measure by $c$ preserves the product while restoring the original radical measure. Thus `normalize` changes only the compact subgroup and its Haar measure. The radical modulus and both embeddings remain unchanged, and the identity isomorphism identifies the parabolics.

# Finite length and support in derivatives of segment products

`product_support_and_finiteLength` inducts on the number of factors of the
actual normalized product, starting from the empty product with empty
support. The single-segment formula gives finite length of each derivative
of the first factor. In the induction step `LeibnizConstituentExtraction`
supplies finite length of the product derivative and locates each simple
constituent in a product of two factor derivatives. The binary product
constituent theorem selects simple subquotients of those two derivatives.
`binaryProductConstituentSupport` adds their supports. The resulting Boolean
choices record which original segments were shortened. Their cuspidal ranks
sum to the derivative order, and the constituent has the residual multiset
as a support.

This formalizes the support selection in Zelevinsky (1980), §4.5, printed
p. 185, `zelevinsky-1980-induced-ii`,
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.

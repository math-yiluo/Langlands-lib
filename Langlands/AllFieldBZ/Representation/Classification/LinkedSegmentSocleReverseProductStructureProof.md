# The two-factor reverse product of linked segment socles

`linkedSegmentSocleReverseProductStructure` proves
`LinkedSegmentSocleReverseProductStructure` over every nonarchimedean local
field. When the second segment precedes the first, the actual reverse
product has a two-step filtration with simple factors. The top factor is
the product of the union and intersection socles, with an empty
intersection omitted. The middle subspace is the unique irreducible
subrepresentation, and its representation is inequivalent to the top
factor.

The theorem applies `linkedSegmentSocleReverseProductStructure_of` with
`segmentSocleExistence`, `unlinkedSegmentSocleProductIrreducible`,
`juxtaposedSegmentSocleReverseProductStructure`,
`linkedSegmentSocleReverseProductQuotientHom`, `segmentSocleDerivative`,
and `segmentSocleProductHighestDerivative`. The induction uses the
juxtaposed result directly and handles a nonempty overlap by comparing
the highest derivatives of the original product and the irreducible
union–intersection product.

The statement and proof follow Zelevinsky's Proposition 4.6, printed
pp. 185–186. The induction uses the constituent-level assertion of
Proposition 4.3, printed p. 184, in its strict subrepresentation containment
form. The retained source is `zelevinsky-1980-induced-ii` with SHA-256
`663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
[Zelevinsky, *Induced representations of reductive p-adic groups II*](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/).

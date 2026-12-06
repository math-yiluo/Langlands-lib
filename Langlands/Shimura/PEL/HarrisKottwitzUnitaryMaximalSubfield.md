# A maximal subfield stable under a unitary involution

Apply the unitary norm-torus theorem to the unit element of the quadratic
field. At every place the identity point has that norm. The theorem supplies
a field of the required degree with a unitary involution and a compatible
embedding at each place. The local-to-global theorem for unitary embeddings
gives a single embedding over the quadratic field that intertwines the
involutions.

The resulting `UnitaryMaximalSubfield` gives the type of field needed to
choose the maximal torus in the vanishing argument of Kottwitz (1992), §2,
Lemma 2. The construction uses `numberFieldUnitaryNormTorus` and
`numberFieldUnitaryEmbedding`.

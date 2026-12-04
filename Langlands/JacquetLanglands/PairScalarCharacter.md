# The scalar characters of a local Jacquet–Langlands pair

Regular division units are dense. In finite-dimensional coordinates, every
nonempty open box over the local field meets the nonvanishing set of the
reduced characteristic polynomial's discriminant. Apply this to the open
subgroup fixing a basis of the finite-dimensional division representation.
Its trace at the chosen regular unit is the dimension and is nonzero.

`IsJacquetLanglandsPair.scalarCharacter_eq` compares the local character
identities at that pair of corresponding elements and at their common
scalar translate. The character transforms by its central scalar on each
side. Cancelling the nonzero trace and the sign gives equality on the scalar
units. This derives the equality from the local character identity of
Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques*, 1984, Introduction §g (pp. 36–37) and §B.2.a (p. 83).

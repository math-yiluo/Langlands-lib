# Lie dimensions in split type E₈

`TypeE8ParabolicDimensionsStatement` takes a split pinning of a simply connected
affine group locally of finite type over a field, and a numbering of its
simple roots by `CartanMatrix.E 8`. It gives Lie dimension 248 for the group
and an actual closed parabolic of Lie dimension 191. The parabolic comes from
a cocharacter with simple-root pairings zero except for a one at vertex
seven, the endpoint of the long arm whose deletion leaves the diagram of
type \(E_7\).

The proof `typeE8ParabolicDimensions` computes Lie dimension as the sum of
the dimension of the pinned maximal torus and the number of roots.
The simple coroots give a basis of the cocharacter lattice by simple
connectedness, and `E8Casimir.card_and_card_negative_endpoint` counts the
240 roots. The column of `E8_columnMatrix` at vertex seven gives the
cocharacter in the simple-coroot basis by `E8_columnMatrix_mul`.
`SplitPinning.dimension_parabolic_add_card_negative` identifies the
parabolic codimension with the number of roots with negative pairing.
The same root certificate counts 57 of these, giving dimension 191.

Platonov and Rapinchuk use these two dimensions in *Algebraic Groups and
Number Theory* (1994), §6.8, Lemma 6.32, printed p. 380. They give the
bound \(248-3(248-191)=77\) for the intersection of three Galois conjugates.

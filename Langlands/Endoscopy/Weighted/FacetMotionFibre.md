# Reduction fibres with a prescribed action on cocharacters

A `DirectionRelation` relates transport-fixed integral forms on the character
lattice. Every fixed form has an image and a preimage. `TransportsPair` asks
that conjugation take the first cocharacter to the second at every parameter
in the multiplicative group of the separable closure. The parameter can in
particular be the ground field uniformizer, giving `MovesCocharacter`.

`motionFibre` consists of geometric points of a subgroup. Their images in the
enclosing group must lie in a specified shifted reduction fibre. Each point
must also transport every pair in the relation. This is the combination needed
for both the ambient leading terms and the action on the split apartment.

The embedded torus commutes with the values of all the cocharacters. The
restriction hypothesis supplies lifts of both ambient shifts to that torus in
the subgroup. Multiplying by the shifts on the left and right therefore
preserves the conjugation conditions. Undoing both multiplications proves the
converse. Thus `motionFibre_nonempty_iff` identifies nonemptiness with
`reachesMotion`, a condition on geometric points at the origin.

For a transport-fixed cocharacter, Galois action on its values acts on the
parameter. Applying a Galois element to the conjugation identity evaluated at
the inverse translate of each parameter preserves the identity. Since the
embedding commutes with Galois action, `motionFibre_stable` follows from
stability of the ambient shifted fibre.

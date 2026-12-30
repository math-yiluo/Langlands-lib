# A pinned frame for a supplied integral model

`givenLaurentFrame` proves `GivenLaurentFrameStatement` in
`GivenLaurentFamilies`. Apply `laurentModel` to the diagram of the given
family. Identifying the resulting diagram with the given one places the two
full rows over the same root datum with the same action. Write $C$ for the
supplied row and $C'$ for the row with the constructed pinned frame. Both are
integral by unramifiedness.

The helper `zeroFace` applies `localFaceModelStatement_holds` to the zero
cocharacter of the common torus of $C$. Every root pairs to zero, so the
identification with the zero roots just equips each root index with its proof
of vanishing. The character lattice map is the identity. This gives a closed
immersion of integral models from $C'$ to $C$, with compatible torus and
weight maps.

`zeroFaceIso` first identifies the generic homomorphism as an isomorphism.
It represents the centralizer of the trivial cocharacter, hence represents the
full subgroup functor. The generic comparison square of the model morphism
then makes its generic pullback an isomorphism. The target model is smooth,
hence flat. The closed immersion criterion
`isIso_of_isClosedImmersion_of_isIso_pullback` now applies over the valuation
ring and gives the isomorphism of integral groups.

In `transferFrame` compose the existing model isomorphism with this integral
isomorphism. After geometric base change, naturality of the tower
isomorphism and the generic comparison square identify the resulting frame
map with the old one followed by the generic homomorphism. For the torus use
the inverse of the face isomorphism after base change. The face inclusion
square gives the required equality of inclusions, retaining the actual Levi
map of $C$. On characters, the inverse of this new frame uses the forward
face isomorphism, so the face weight identity transports each weight directly.
The split pinning, action and twist remain unchanged.

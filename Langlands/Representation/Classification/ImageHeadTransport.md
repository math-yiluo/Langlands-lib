# Irreducible images as irreducible heads, transported along isomorphisms

Module `Langlands.Representation.Classification.ImageHeadTransport`.

## Declarations

- `Langlands.Classification.isIrreducible_of_bijective_intertwiningMap` shows that if a bijective
  intertwiner `ρ → σ` exists and `σ` is irreducible, then `ρ` is irreducible. Both are
  simple modules over the group algebra or neither is
  (`LinearMap.isSimpleModule_iff_of_bijective`).
- `Langlands.Classification.isIrreducibleHead_range_of_iso`. Let `X ≅ X'` and `Y ≅ Y'` be
  isomorphisms of smooth representations, assume the image of every nonzero intertwiner
  `X' → Y'` is irreducible and `X` has an irreducible head (`HasIrreducibleHead`). Then
  for every nonzero intertwiner `A : X → Y`, the image `A.range.toRepresentation` is an
  irreducible head of `X` (`IsIrreducibleHead`).

## Proof

The two equivalences (`SmoothRep.equivOfIso`) transport `A` to a nonzero map `X' → Y'`.
Applying the equivalence of `Y` to the image of `A` gives a
bijective intertwiner onto the image of the transport, so the image of `A` is irreducible.
The corestriction `q : X → A.range` is surjective. For a head `π` of `X`, both `q` and
any surjection `q'` onto an irreducible representation have kernel the head kernel
(`IsIrreducibleHead.headKernel_eq`), so their kernels coincide.

## Provenance

Internal.

# Type D parity on the complexified compact Cartan

`Frame.PreservesParity` says that for every signed placement in a chamber, applying a given complex Weyl element to the complexified weight form gives the form of some placement of the same parity. In even dimension `preservesParity` proves this property for the whole root reflection group. The hypotheses are `IsConnectedRealPoints`, a compact Cartan, a positive system and the frame's standard coroot table.

The proof uses the following steps.

1. A frame coordinate has absolute value one on the compact Cartan. Evaluate it at the exponential of an element of the norm-one Cartan algebra. Since the split Lie algebra vanishes, the map to the Cartan algebra is surjective. Taking norms in the exponential identity gives `form_imaginary`, hence `weightForm_imaginary`.
2. `slice_reflection` uses the root and normalized coroot identifications of `CompactCartanRegularOrbit`. On an imaginary form the coroot value is real by `compactCartanForm_corootElement`. The complex reflection formula then reduces to extension of `compactCartanReflectWeight`. `exists_move_reflect` in `ProductRealRootMove` supplies a placement of the required parity.
3. The property composes by transitivity of sign equality. `ReflectionRoot.closure_range` gives generation, and subgroup induction proves the property simultaneously for a word and its inverse since every generating reflection squares to one.

For a real Cartan normalizer element and a fixed form, `exists_slice_action` identifies the transported form with a point in the complex Weyl orbit. The central character on the compact Cartan is invariant under conjugation. Expressing both characters on the complex slice and applying `cartanSliceParameterCharacter_eq_iff` gives the orbit assertion, as in the centralizer argument in `ComponentCartanBound`.

Finally `normalizerTransport_exponent` combines these results using injectivity of extension to the slice. Linear independence of the frame forms supplies the standard coroot table. This proves preservation of the parity class at the level of differentials and makes no transitivity assertion for the real Weyl group.

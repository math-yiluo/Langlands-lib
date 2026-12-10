# Compact equivalences of Harris families from orthogonal decompositions

Module `Langlands.Representation.RealReductive.Bridge.HarrisCompactFamilyOfEmbeddings`.

`HarrisCompactFamilyEquivalent D C Q Q'` (module
`Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs`) says that the products of the finite
parts of two families of Harris representations are equivalent under the compact group
`K∞ = D.archimedeanCentralizer C`. This module derives it from orthogonal decompositions of two
admissible Hilbert representations of `harrisSimilitude D C` related by an equivalence that
commutes with the maximal compact subgroup `K` of `harrisSimilitude D C`. The content is
internal to the Library.

## Results

- `RealRepresentation.mem_harishChandraSpace_iff_of_hasCentralCharacter`: for a Harris
  representation `P` with a central character, the finite part of `P` is the Harish-Chandra
  space of its Hilbert representation. This is clause (iii) of the representation clause of
  `harrisSimilitudeRepresentationBridge`, applied to the restriction of the central character
  to the positive scalars.
- `harrisFinitePartEquiv D C Q hQ`: for a family `Q` of Harris representations with one central
  character, the product of the finite parts is identified with the product of the
  Harish-Chandra spaces.
- `harrisCompactFamilyEquivalent_of_orthogonalEmbeddings`: let the families `Q i` and `Q' j`,
  all with the central character `χ`, be the summands of finite orthogonal decompositions, by
  intertwining isometric embeddings with dense sum, of Hilbert representations `π` and `π'` of
  `G` that are admissible for `K`. A linear equivalence `T : π ≃ π'` commuting with `K` gives
  `HarrisCompactFamilyEquivalent D C Q Q'`.

Proof of the last item: compose `harrisFinitePartEquiv` for `Q`, the identification of the
product of Harish-Chandra spaces with the Harish-Chandra space of `π`
(`orthogonalSumHarishChandraEquiv`), the restriction of `T` to Harish-Chandra spaces
(`harishChandraSpaceEquivOfCompact`), and the inverses of the corresponding maps for `Q'`. The
resulting linear equivalence commutes with the elements of `K∞` that lie in `K`: on the `j`-th
component it is `v ↦ (e' j)* (T (∑ i, e i v_i))`, and each of the maps `e i`, `T`, `(e' j)*`
commutes with `K` (`orthogonalComponent_intertwines`). The group clause of the similitude
bridge (`harrisSimilitudeGroupBridge`) and one central character then extend it to all of `K∞`
(`harrisCompactFamilyEquivalent_of_maximalCompact`, module
`Langlands.Shimura.PEL.HarrisCompactFamilyCentralTransfer`).

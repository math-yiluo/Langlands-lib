# The properties of the canonical extension from the Katz–Gabber retraction theorem

Module `Langlands.Correspondence.Laumon.CanonicalExtensionReduction`, namespace
`Langlands.Henniart.Laumon`.

## The statements

- `GmBaseChangeSpecialStatement`: take a finite extension `k₁` of a finite field `k`, an end `e`,
  and a lisse sheaf `F` on `𝔾_{m,k}` on whose stalk at `gmEndPoint k e` the special cover kernel
  relative to `e` acts trivially. Then on the stalk at `gmEndPoint k₁ e` of the pullback of `F`
  along `gmBaseChange k k₁`, the special cover kernel over `k₁` relative to `e` acts trivially.
  Mathematically, the pullback of a special cover is special: tameness at the opposite end is
  preserved, and the geometric monodromy group of the pullback is a subgroup of that of the
  cover, so it still has a single Sylow `p`-subgroup. The monodromy over `k` is taken with the
  auxiliary separably closed field `endGenericClosure k`, and over `k₁` with
  `endGenericClosure k₁`. The statement therefore compares the monodromies of `F` for two
  different auxiliary fields.
- `CanonicalExtensionMonodromyReductionStatement`: `KatzGabberRetractionStatement` and
  `GmBaseChangeSpecialStatement` imply `CanonicalExtensionMonodromyStatement`, all at the same
  universe.

## The proof

`canonicalExtensionMonodromy_of_retraction` proves the reduction. Let `r` be a Katz–Gabber
retraction at `e`. The third clause of `KatzGabberRetractionStatement` gives
`r.ker = coverKernel (gmEndPoint k e) (specialCover k e)`. The ten clauses of
`CanonicalExtensionMonodromyStatement` then follow from the module
`Langlands.Correspondence.Laumon.CanonicalExtensionProperties` and from
`Langlands.Correspondence.Laumon.CanonicalExtensionBaseChange`:

1. local monodromy: `canonicalExtension_localMonodromy`;
2. tameness at the opposite end: `canonicalExtension_isTameLisseAt`;
3. speciality: `canonicalExtension_special`;
4. uniqueness: `nonempty_iso_canonicalExtension`;
5. finite geometric monodromy: `canonicalExtension_finite_geometric`;
6. functoriality: `canonicalExtensionStalkEquiv_gmStalkMap` and `eq_canonicalExtensionMap`;
7. exactness: `canonicalExtensionMap_shortExact`;
8. tensor products: `canonicalExtension_tensor`;
9. constant twists: `canonicalExtension_upperStar_gmStructure`, with
   `coverKernel_specialCover_le_gmGeometricSubgroup`;
10. base change: `exists_isEndGaloisBaseChange` for the existence of base-change data, and
    `canonicalExtension_upperStar_gmBaseChange` for each choice. The kernel of the retraction
    `r₁` over `k₁` is given by `KatzGabberRetractionStatement` at `k₁`. The speciality of the
    pullback of the canonical extension, which is special by clause 3, is given by
    `GmBaseChangeSpecialStatement`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

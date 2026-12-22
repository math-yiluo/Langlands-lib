# The χ-data comparison as a consequence of its inputs

`ChiDataComparisonReductionStatement` is the implication from seven statements of the
Library to `ChiDataComparisonStatement` of `Langlands.Endoscopy.Cover.ChiDataComparison`,
the comparison of Kaletha, *On L-embeddings and double covers of tori over local fields*,
§§3.2, 3.4 and 4.1, with Langlands–Shelstad, *On the definition of transfer factors*,
§§2.5–2.6.3. The hypotheses are the statements themselves, at the universe levels at which
the comparison uses them:

- `AdmissibleRootsStatement` (`Cover.AdmissibleSet`), for the passage from χ-data on the
  roots of $T$ in $G$ to χ-data of the cover datum `CoverDatum.ofRoots`;
- `AdmissibleCharacterStatement` (`Cover.AdmissibleCharacter`), the genuine character of
  Kaletha Definition 3.2.1, the ordinary character of ζ-data and their multiplicativity;
- `ChiParameterStatement` (`Cover.ChiParameter`), the χ-parameter of Kaletha
  Definition 3.4.5, its dependence on the choice of representatives and the orbit product
  of ζ-data (Kaletha Lemma 3.4.4);
- `RootChiParameterStatement` (`Cover.RootChiParameter`), the matching of Kaletha's
  representatives with the transversals of LS (2.5) and the equality of the two cochains;
- `PinnedTitsProductStatement` (`Cover.PinnedTitsProduct`), the Tits representatives and
  the pinned lift of LS §2.1.A;
- `CanonicalEmbeddingStatement` (`Cover.CanonicalEmbedding`), the canonical map (4.1.1)
  and the twist of a parameter lift;
- `GenuineCorrespondenceStatement` (`Cover.GenuineCorrespondence`), for its compatibility
  with ζ-data under an ordinary torus correspondence (Kaletha Theorem 3.4.3).

The level parameters are `u` (the fields and group schemes), `v` (the index type of the
root pairing) and `w` (the Weil group). This file states the implication and does not
prove it; `Cover.ChiDataComparisonReductionProof` proves it as
`chiDataComparisonReduction`.

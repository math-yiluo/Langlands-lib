# The order of the finite reductive quotient at a vertex, relative rank one

Module `Langlands.Geometry.Building.DepthZero.RankOneVertexQuotientOrder`, namespaces
`Langlands.Geometry.Building.ValuationBuildingData`,
`Langlands.Geometry.Building.ParahoricBuildingData.IsBuildingTitsSystem` and
`Langlands.Geometry.Building.KPBuildingDatum`.

## Content

Let `D` be KP building data (`KPBuildingDatum`) over a non-archimedean local field `F` with
residue field `𝓀`, satisfying the group axioms (`D.SatisfiesGroupAxioms`), and let
`T : AffineRootSystem.RankOneChart D.base.affineRoots` be a rank-one chart of its affine roots.
Let `y` be a vertex of the reduced building lying in the facet `x`, let `C` be a chamber whose
closure contains `y`, and let `c` be the number of chambers whose closure contains `y`. The main
theorem `card_reductiveQuotientPoints_vertex` states

```text
#Ḡ_x(𝓀) = #Ḡ_C(𝓀) · (c − 1) · c,
```

where `Ḡ_x(𝓀) = D.reductiveQuotientPoints x` is the group of `𝓀`-points of the finite
reductive quotient of the facet `x` (KP Axiom 4.1.22). The theorem has one hypothesis
beyond the group axioms: for every chamber `C' ≠ C` whose closure contains `y`,

```text
G(F)_{C,0+} ∩ G(F)_{C',0+} ⊆ G(F)_{x,0+},
```

with `G(F)_{F,0+} = facetPositiveSubgroup D F` the positive subgroup of a facet (KP Axiom
4.1.22(7)). In terms of `Ḡ_x`: the images of `G(F)_{C,0+}` and `G(F)_{C',0+}` in `Ḡ_x(𝓀)` are
the `𝓀`-points of the unipotent radicals of two distinct Borel subgroups, and the hypothesis
says that these meet trivially. Mathematically this holds in relative rank one, where two
distinct Borel subgroups of `Ḡ_x` are opposite; in this module it is a hypothesis of the
theorem, and the module does not prove it.

### Mathematical origin

The formula is the order formula of a finite group with a BN-pair of rank one,
`|Ḡ_x(𝓀)| = |B̄(𝓀)| · (|Ū(𝓀)| + 1)`. Here `B̄(𝓀)` is the image of the Iwahori subgroup of
`C`, `Ū(𝓀)` is its unipotent radical, the `|Ū(𝓀)| + 1 = c` Borel subgroups correspond to the
chambers through `y`, and `|B̄(𝓀)| = #Ḡ_C(𝓀) · |Ū(𝓀)|`. The Lean proof does not go through
the structure of `Ḡ_x`. It computes indices of subgroups of `G(F)`, using the Tits system of
KP Axiom 4.1.9, the Iwahori decomposition of KP Axiom 4.1.16, the reductive quotients and
positive radicals of KP Axiom 4.1.22, and two pro-`p` facts from the Library's
`Langlands.BruhatTits.MaximalProP` modules (cf. KP Proposition 13.5.2): positive subgroups are
pro-`p` (`isProP_facetPositiveSubgroup`), and every pro-`p` subgroup of a chamber fixer lies in
its positive subgroup (`le_chamber_positive_of_isProP`).

## Declarations

### `ValuationBuildingData.chambersThrough`

`B.chambersThrough y` is the set of chambers `C` of the reduced building of `B` (`IsChamber
C.val`) with `y ∈ B.buildingFacetClosure C`. `mem_chambersThrough` unfolds membership.

### `IsBuildingTitsSystem.exists_second_chamber_apartment_vertex`

Let `P` be parahoric building data satisfying the apartment axioms, with a building Tits system
`hT : P.IsBuildingTitsSystem Ca π Sgen` at an apartment chamber `Ca` (KP Axiom 4.1.9). Let `T`
be a rank-one chart, `Ca = (n, n + 1)` in its coordinate, and `x` an apartment point of
coordinate `n` or `n + 1`. Write `I = chamberZeroStabilizerIn Ca` for the Iwahori subgroup and
`G(F)^0_x` for the stabilizer of the facet of `apartmentMap x`. The theorem states:

1. `I ≤ G(F)^0_x`;
2. the number of chambers whose closure contains `apartmentMap x` is `[G(F)^0_x : I]`;
3. there is an apartment chamber `Ca'` with `apartmentMap '' Ca' ≠ apartmentMap '' Ca` and
   `apartmentMap x` in the closure of its image, such that, if `[I : I ∩ I']` is finite for
   the stabilizer `I'` of `apartmentMap '' Ca'` (indices taken in `G(F)`), that number of
   chambers is `[I : I ∩ I'] + 1`.

Proof. The stabilizer `G(F)^0_x` is the standard parabolic subgroup of one simple reflection
(`exists_facetZeroStabilizer_eq_singleton`), so it contains `I`. Part 2 is
`ncard_chambers_mem_closure_eq_relIndex`. For part 3, `ncard_chambers_apartment_vertex` gives
an element `m` of `N(F) ∩ G(F)^0` with `m ∈ G(F)^0_x`, `m ∉ I`, and count
`[I : I ∩ m I m⁻¹] + 1` when the index is finite. Take `Ca' = m · Ca`. Then `m I m⁻¹` is the
stabilizer of `apartmentMap '' Ca'` (`zeroStabilizerIn_smul`,
`normalizer_smul_image_apartmentMap`), and the index is transported to `G(F)` by
`Subgroup.relIndex_map_map_of_injective` and `map_zeroStabilizerIn`. If the two images were
equal, `m I m⁻¹ = I` and hence `m ∈ I` (`conjugate_borel_eq_self_iff`), a contradiction. The
stabilizer of `apartmentMap '' Ca'` lies in `G(F)^0_x`, since `m` does, so the facet of
`apartmentMap x` precedes the image of `Ca'` (`facetPrecedes_iff`), which puts
`apartmentMap x` in its closure (`mem_buildingFacetClosure_iff_facetPrecedes`).

### Translation and indices

- `facetZeroFixer_translateFacet`: the fixer in `G(F)^0` of `g · F` is `g (fixer of F) g⁻¹`.
  The pointwise fixer conjugates, and `G(F)^0` is normal (`normal_zeroSubgroup`).
- `facetPositiveSubgroup_translateFacet`: for a chamber `C`,
  `G(F)_{g·C,0+} = g G(F)_{C,0+} g⁻¹`. This is `chamber_positive_eq_conjugate_of_zeroFixer_eq`
  applied to the previous item.
- `relIndex_conjugateSubgroup`: conjugation preserves relative indices.
- `card_reductiveQuotientPoints_eq_relIndex`: `#Ḡ_x(𝓀) = [G(F)^0_x : G(F)_{x,0+}]` for every
  facet `x`. The reduction map identifies `Ḡ_x(𝓀)` with the parahoric modulo its radical
  (`depthZeroQuotientEquiv`, `ker_parahoricReduction`), and the parahoric is the fixer
  (`neutral_points` of the Bruhat–Tits group schemes).
- `finite_reductiveQuotientPoints`: `Ḡ_x(𝓀)` is finite, by
  `finite_quotientPoints_of_isConnectedReductive`.
- `inf_facetZeroFixer_le_facetPositiveSubgroup`: for any facet `C` and chamber `C'`,
  `G(F)_{C,0+} ∩ G(F)^0_{C'} ⊆ G(F)_{C',0+}`. The left side is a compact subgroup of the
  pro-`p` group `G(F)_{C,0+}`, hence pro-`p` (`isProP_facetPositiveSubgroup`,
  `IsProPSubgroup.of_compact_le`), and every pro-`p` subgroup of a chamber fixer lies in its
  positive subgroup (`le_chamber_positive_of_isProP`).
- `relIndex_chamberFixer_eq_relIndex_positive`: for apartment chambers `Ca`, `Ca'` with fixers
  `I`, `I'` and positive subgroup `I⁺` of `Ca`, `[I : I ∩ I'] = [I⁺ : I⁺ ∩ I']`. Every element of
  `I` is `u z` with `u ∈ I⁺` and `z ∈ Z(F)^0` (`exists_chamber_positive_mul_centralizerZero`,
  from the Iwahori decomposition), and `Z(F)^0 ⊆ I'` (`map_centralizerZero_le`), so
  `relIndex_eq_relIndex_of_forall_exists` applies.

### `KPBuildingDatum.card_reductiveQuotientPoints_vertex`

The statement is the one in the Content section; `c` is `(D.base.chambersThrough y).ncard`.

Proof. Write the chamber as `C = g · C₀` with `C₀` the image of an apartment chamber
`Ca = (n, n + 1)`, and the vertex as `y = g · v` with `v` a vertex of `Ca`
(`buildingFacetVertices_eq_image`, `RankOneChart.isVertex_iff`,
`RankOneChart.mem_facetClosure_iff`). Let `x₀` be the facet of `apartmentMap v`, so that
`x = g · x₀` (`buildingFacetAt_eq_iff_mem`). Write `P_F` for the fixer of a facet `F` in
`G(F)^0` and `P_F⁺` for its positive subgroup.

1. `exists_second_chamber_apartment_vertex` at `v` gives the second apartment chamber `Ca'`,
   with image `C₁`, and `C' = g · C₁` is a chamber through `y` different from `C`
   (`isChamber_translateFacet_iff`, `smul_mem_buildingFacetClosure_translateFacet_iff`,
   `translateFacet_inv_translateFacet`).
2. The setwise stabilizers of the theorem are the fixers `P_{C₀}`, `P_{C₁}`, `P_{x₀}`
   (`zeroStabilizer_eq_chamberFacetZeroFixer`, `map_facetZeroStabilizer_eq_facetZeroFixer`).
   With `ncard_chambers_smul` and conjugation by `g`, `c = [P_x : P_C]` and `P_C ≤ P_x`.
3. Let `d = [P_{C₀} : P_{C₀} ∩ P_{C₁}]`. By `relIndex_chamberFixer_eq_relIndex_positive` and
   conjugation, `d = [P_C⁺ : P_C⁺ ∩ P_{C'}]`.
4. `P_x⁺ = P_C⁺ ∩ P_{C'}`. Since `x` precedes `C` and `C'`
   (`mem_buildingFacetClosure_iff_facetPrecedes`), `P_x⁺ ⊆ P_C⁺ ∩ P_{C'}⁺ ⊆ P_C⁺ ∩ P_{C'}`
   (`facetPositiveSubgroup_le_of_precedes`). Conversely,
   `P_C⁺ ∩ P_{C'} ⊆ P_C⁺ ∩ P_{C'}⁺` (`inf_facetZeroFixer_le_facetPositiveSubgroup`), which lies
   in `P_x⁺` by the hypothesis. Hence `[P_C⁺ : P_x⁺] = d` (`Subgroup.inf_relIndex_left`).
5. Along `P_x⁺ ≤ P_C⁺ ≤ P_C ≤ P_x` and `card_reductiveQuotientPoints_eq_relIndex`,
   `#Ḡ_x(𝓀) = d · #Ḡ_C(𝓀) · c` (`Subgroup.relIndex_mul_relIndex`).
6. `#Ḡ_x(𝓀) ≠ 0` (`finite_reductiveQuotientPoints`), so `d ≠ 0`. Part 3 of
   `exists_second_chamber_apartment_vertex`, with `ncard_chambers_smul`, then gives `c = d + 1`,
   and the formula follows.

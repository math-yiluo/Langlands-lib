# Dynamic subgroups of the reductive quotient at a vertex, relative rank one

Module `Langlands.Geometry.Building.DepthZero.RankOneVertexLieDimension`, namespace
`Langlands.Geometry.Building.KPBuildingDatum`.

## Setting and notation

Let `D` be KP building data (`KPBuildingDatum`) of an affine group `G` over a non-archimedean
local field `F` with residue field `𝓀 = 𝓀[F]`, satisfying the group axioms
(`D.SatisfiesGroupAxioms`). For a facet `x` of the reduced building:

- `G(F)_{x,0+} = facetPositiveSubgroup D x` is the positive subgroup and
  `G(F)_x^0 = facetZeroFixer D x` the connected fixer;
- `Ḡ_x = (D.quotients.quotient x).quotient` is the specified reductive quotient of the neutral
  special fibre of the model `D.models.facetModels.model x` (KP Axiom 4.1.22), and
  `red = (D.quotients.quotient x).parahoricReduction` is the reduction map from the integral
  points of the neutral model to `Ḡ_x(𝓀)`;
- for a subgroup `K` of `Ḡ_x(𝓀)`, `red⁻¹(K)` is its preimage, viewed as a subgroup of `G(F)`
  through the inclusion of the integral points;
- `Ḡ_C(𝓀) = D.reductiveQuotientPoints C`, and `D.base.chambersThrough y` is the set of chambers
  whose closure contains `y`;
- `T : AffineRootSystem.RankOneChart D.base.affineRoots` is a rank-one chart of the affine roots
  (relative rank one).

For a cocharacter `χ` of `Ḡ_x`, `U(χ)`, `Z(χ)` and `P(χ)` are its contracting subgroup,
centralizer and parabolic (`Dynamic.unipotent`, `Dynamic.centralizer`, `Dynamic.parabolic`),
with groups of `𝓀`-points `RationalPoint.unipotent χ`, `RationalPoint.levi χ` and
`RationalPoint.parabolic χ`.

## Content

- `relIndex_ker_comap_of_surjective`: for a surjective group homomorphism `f` and a subgroup
  `K` of the target, the kernel of `f` has index `#K` in `f⁻¹(K)`.
- `relIndex_facetPositiveSubgroup_reductionPreimage`: `[red⁻¹(K) : G(F)_{x,0+}] = #K` for every
  subgroup `K` of `Ḡ_x(𝓀)`.
- `exists_incident_dynamic`: for every cocharacter `χ` of `Ḡ_x` there is a facet `F'` with
  `x` in its closure such that `G(F)_{F',0+} = red⁻¹(U(χ)(𝓀))` and
  `G(F)_{F'}^0 ⊆ red⁻¹(P(χ)(𝓀))`.
- `ncard_chambersThrough_sub_one_le`: let `y` be a vertex in the facet `x` and `C` a chamber
  whose closure contains `y`. In relative rank one, if `G(F)_{x,0+}` has finite index in
  `G(F)_{C,0+}`, then `c − 1 ≤ [G(F)_{C,0+} : G(F)_{x,0+}]`, where `c` is the number of
  chambers through `y`.
- `isChamber_of_facetPrecedes`: in relative rank one, a facet `F' ≠ x` with `x` in its closure
  is a chamber.
- `exists_chamber_card_unipotent_card_levi`: let `y` be a vertex in `x` with `c` chambers
  through it and `χ` a cocharacter of `Ḡ_x` with `#U(χ)(𝓀) ≠ 1`. In relative rank one there is
  a chamber `C` with `c − 1 ≤ #U(χ)(𝓀)` and `#Ḡ_C(𝓀) ≤ #Z(χ)(𝓀)`.
- `add_le_lieDimension_reductiveQuotient`: let `y` be a vertex in `x` with `q ^ m + 1` chambers
  through it, `q = #𝓀`, and suppose `#Ḡ_C(𝓀) > q − 1` for every chamber `C`. Let `S̄` be a
  one-dimensional split torus with a closed subgroup inclusion `j : S̄ → Ḡ_x`, and `α` a
  character of `S̄` such that `α` and `−α` are roots of `S̄` on the Lie algebra of `Ḡ_x`. In
  relative rank one, `2 m + 2 ≤ Lie.dimension Ḡ_x`.

### Mathematical origin

The last theorem is a dimension estimate for the reductive quotient at a vertex, in the spirit
of the dimension comparison of Kaletha–Prasad, Proposition 8.4.14, but obtained from point
counts. By KP Axiom 4.1.22(5) the facets incident to `x` correspond to the parabolic subgroups
of `Ḡ_x`. The positive subgroup of an incident facet is the preimage, under reduction from the
parahoric of `x` to `Ḡ_x`, of the `𝓀`-points of the unipotent radical of its parabolic: this is
the Library theorem `facetReductiveImage_radicalPreimage`
(`Langlands.BruhatTits.MaximalProP.FacetRadicalPreimage`), which combines the smooth connected
unipotent kernel of the projection to the parabolic image, the comparison of radicals along that
projection and the lifting of rational points over the finite field `𝓀` with the inclusion of
the lower positive subgroup in the upper one supplied by Axiom 4.1.22(7).

Let `ν` be a cocharacter of `S̄` with `⟨α, ν⟩ > 0`. The parabolic `P(ν)` is proper, so it
corresponds to a facet `C` strictly above `x`, which in relative rank one is a chamber through
`y`, and
`#U(ν)(𝓀) = [G(F)_{C,0+} : G(F)_{x,0+}] ≥ c − 1 = q^m`. Since `U(ν)` is split unipotent,
`dim U(ν) ≥ m`. The same holds for `−ν`. The `𝓀`-points of `Z(ν)` number at least
`#Ḡ_C(𝓀) > q − 1 = #S̄(𝓀)`, so the centralizer `Z(ν)`, which contains `S̄`, is strictly
larger than `S̄`, and `dim Z(ν) ≥ 2`. The dynamic decomposition
`dim Ḡ_x = dim U(ν) + dim Z(ν) + dim U(−ν)` gives the bound.

## Proofs

- `relIndex_ker_comap_of_surjective`: the kernel is the preimage of `⊥`, and indices of
  preimages under a surjection are indices of the subgroups (`Subgroup.relIndex_comap`,
  `Subgroup.map_comap_eq_self_of_surjective`, `Subgroup.relIndex_bot_left`).
- `relIndex_facetPositiveSubgroup_reductionPreimage`: by the reductive-quotient clause of the
  axioms, `red` is surjective (`SpecialFibreQuotientData.parahoricReduction_surjective`) with
  kernel `G(F)_{x,0+}` (`SpecialFibreQuotientData.ker_parahoricReduction`), and `G(F)_{x,0+}`
  lies in the integral points (`positivePoints_le_integralPoints`). The index is computed inside
  the integral points (`Subgroup.relIndex_map_map_of_injective`) by the previous lemma.
- `exists_incident_dynamic`: the parabolic `P(χ)` of the connected reductive `Ḡ_x` is
  represented by a smooth connected affine closed subgroup (`Dynamic.Affine.parabolicHom`,
  `dynamicSmooth`, `DynamicConnected.connectedSpace_of_isRepresentedBy_parabolic`), whose
  unipotent radical `r` exists by `unipotentRadicalExistence`; the range of `r` is `U(χ)`
  (`Dynamic.range_comp_radical_eq_unipotent_of_reductive`). `P(χ)` is a parabolic functor
  (`isParabolicFunctor_dynamic`), so the facet-parabolic bijection of the axioms
  (`parabolic_order`, `HasFacetParabolicOrderBijection.surjective`) gives an incident facet
  `F'` whose reductive image `φ.reductiveImage` (for the model morphism `φ` from `F'` to `x`) is
  `P(χ)`. Transporting `r` along the isomorphism of the two representatives,
  `facetReductiveImage_radicalPreimage` identifies `G(F)_{F',0+}` with `red⁻¹(U(χ)(𝓀))`. For
  the fixer: `G(F)_{F'}^0` is the group of integral points of the neutral model at `F'`
  (`neutral_points` clause of the Bruhat–Tits group scheme axioms); such a point maps into the
  integral points at `x` (`neutral_integralPointMap`), and by naturality of reduction
  (`neutral_reduction_naturality`, `SchematicImage.projection_inclusion`) its reduction factors
  through the reductive image, which is `P(χ)`.
- `ncard_chambersThrough_sub_one_le`: write `C = g · C₀` with an apartment chamber `C₀`, which
  in the chart coordinate is an interval `(n, n + 1)`, and `y = g · v` with `v` an endpoint. The
  building Tits system (`hD.titsSystem`) and
  `IsBuildingTitsSystem.exists_second_chamber_apartment_vertex` give a second apartment chamber
  `C₁` with `v` in its closure such that the chambers through `v` number `d + 1`, where
  `d = [G(F)_{C₀}^0 : G(F)_{C₀}^0 ∩ G(F)_{C₁}^0]`; translating by `g`
  (`ValuationBuildingData.ncard_chambers_smul`), the chambers through `y` number `d + 1`. With
  `C' = g · C₁`, `relIndex_chamberFixer_eq_relIndex_positive` and conjugation give
  `[G(F)_{C,0+} : G(F)_{C,0+} ∩ G(F)_{C'}^0] = d`. Since `y` lies in the closures of `C` and
  `C'`, `G(F)_{x,0+} ⊆ G(F)_{C,0+} ∩ G(F)_{C'}^0` (`facetPositiveSubgroup_le_of_precedes`,
  `facetPositiveSubgroup_le_facetZeroFixer`), so `d` divides the nonzero index
  `[G(F)_{C,0+} : G(F)_{x,0+}]` and is at most it.
- `isChamber_of_facetPrecedes`: `F' = g · Fa'` for an apartment facet `Fa'`, which in relative
  rank one is a vertex or a chamber (`RankOneChart.isFacet_iff`). If `Fa'` is a vertex `{z}`,
  its closure is `{z}` (`RankOneChart.facetClosure_eq_singleton`), so the apartment facet of `x`
  is `{z}` as well and `x = F'`, a contradiction.
- `exists_chamber_card_unipotent_card_levi`: take `F'` from `exists_incident_dynamic`. Then
  `[G(F)_{F',0+} : G(F)_{x,0+}] = #U(χ)(𝓀) ≠ 1`, so `F' ≠ x` and `F'` is a chamber by
  `isChamber_of_facetPrecedes`; its closure contains `y`. The first inequality is
  `ncard_chambersThrough_sub_one_le` (the index is finite because `Ḡ_x(𝓀)` is finite,
  `finite_reductiveQuotientPoints`). For the second, let `A = red⁻¹(P(χ)(𝓀))`. Then
  `[A : G(F)_{x,0+}] = #P(χ)(𝓀) = #U(χ)(𝓀) · #Z(χ)(𝓀)` (`Dynamic.card_parabolic_eq`), so
  `[A : G(F)_{F',0+}] = #Z(χ)(𝓀)`. Since `G(F)_{F'}^0 ⊆ A` and
  `#Ḡ_{F'}(𝓀) = [G(F)_{F'}^0 : G(F)_{F',0+}]` (`card_reductiveQuotientPoints_eq_relIndex`),
  `#Ḡ_{F'}(𝓀) ≤ #Z(χ)(𝓀)`.
- `add_le_lieDimension_reductiveQuotient`: `S̄` has `q − 1` points
  (`IsSplitTorus.card_rationalPoints`). Choose `ν` with `⟨α, ν⟩ > 0`
  (`IsSplitTorus.exists_latticePairing_pos`); then `⟨−α, −ν⟩ > 0`. For `ξ = ν` and `ξ = −ν` the
  tangent space of `U(ξ)` is nonzero (`Dynamic.finrank_unipotent_pos_of_mem_roots`), so
  `#U(ξ)(𝓀) = q ^ dim U(ξ) ≠ 1` (`Dynamic.card_unipotent_eq_pow_finrank`). Then
  `exists_chamber_card_unipotent_card_levi` gives `q ^ m ≤ q ^ dim U(ξ)`, so `m ≤ dim U(ξ)`,
  and a chamber `C` with `q − 1 < #Ḡ_C(𝓀) ≤ #Z(ξ)(𝓀)`, so
  `1 = dim S̄ < dim Z(ξ)` (`Dynamic.lieDimension_lt_finrank_centralizer`). The tangent
  dimensions of `U(ν)`, `Z(ν)` and `U(−ν)` sum to `Lie.dimension Ḡ_x`
  (`RelativeRoot.finrank_signed_dynamic_tangentSubmodules`), which is therefore at least
  `m + 2 + m`.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge University
  Press, 2023: Axiom 4.1.22 (printed pp. 163–164, PDF pp. 194–195); Proposition 8.4.14 (printed
  p. 306, PDF p. 337). Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`.
- Brian Conrad, Ofer Gabber and Gopal Prasad, *Pseudo-reductive groups*, second edition,
  Cambridge University Press, 2015: Proposition 2.1.8 (printed p. 53, PDF p. 79). Literature ID
  `conrad-gabber-prasad-2015-pseudo-reductive`.

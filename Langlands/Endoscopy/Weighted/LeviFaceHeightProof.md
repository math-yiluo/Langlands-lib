# Actual heights on the Levi subgroups of the faces of the connected centralizer

This module proves `leviFaceHeight_of`: the statement `LeviFaceHeightStatement`
of `Langlands.Endoscopy.Weighted.CentralizerFace` (Waldspurger, *L'endoscopie
tordue n'est pas si tordue: intégrales orbitales*, §4.4, pp. 146–147) follows
from two statements about tori:

- `IntegralModel.TorusModelCocharacterStatement`: every `F`-cocharacter of the
  generic fibre of a torus over the integers `𝒪_F` of a non-archimedean local
  field extends to a cocharacter over `𝒪_F`;
- `SplitTorusRootNegationStatement`: for a homomorphism `i : T → G` from a split
  torus to a connected reductive group, the relative roots of `i` are closed
  under negation.

The theorem takes these two statements as hypotheses `h1`, `h2`; this module
does not prove them. Notation is that of `CentralizerFace` and of the module
`Langlands.Endoscopy.Weighted.LeviFaceCocharacters`: `D = P.D`, the model
`K_η = C.model`, the Levi `L.R`, the root realization `Rr` through `i₀ : A₀ → D`,
the torus `A_R` of `V` with `f = V.f`, the subtorus space `a = Rr.subtorusSpace f`,
the height data `HD` on `D`, a face `Q` with Levi subgroup `L_Q = FLv.group`,
its inclusion `incl = FLv.incl` into `D` and the cocharacter `ν = FLv.ν` of
`A_R` with `posSet R (vector (ν ≫ f)) = Q`. Write `χ_ν` for the cocharacter
`ν ≫ f ≫ i₀` of `D`; `L_Q` is its dynamic centralizer `Z(χ_ν)`.

## Auxiliary results

- `RootRealization.vector_add`, `vector_zsmul`, `vectorHom`,
  `vector_comp_zsmul_add`: the vector `Rr.vector` of a cocharacter of `A₀` is
  additive, so `ν' ↦ Rr.vector (ν' ≫ f)` is an additive map on the cocharacters
  of `A_R`, and the vector of `(n • ν + ν') ≫ f` is
  `n • vector (ν ≫ f) + vector (ν' ≫ f)`.
- `RootRealization.exists_regular_of_mem_parabolics f hS`: every chamber `S`
  of a root set `R'` in `Rr.subtorusSpace f` is `posSet R' (vector (ν' ≫ f))`
  for a cocharacter `ν'` of `A` whose vector is `R'`-regular. Proof: the vectors
  of the cocharacters form an additive subgroup spanning the subtorus space,
  and `GMFamily.exists_mem_addSubgroup_of_mem_parabolics` finds a regular
  element of that subgroup in every chamber.
- `FaceLevi.exists_refinement FLv hneg hN ν' hreg`: let `R` be closed under
  negation, let `HD.N` be realized by unipotent radicals (`RealizesUnipotent`),
  and let `ν'` be a cocharacter of `A_R` with vector regular for the roots
  `leviRoots R Q` of `L_Q`; let `S` be its chamber of `leviRoots R Q` and `τ`
  the cocharacter `ν' ≫ f ≫ i₀`. Then there is `n : ℤ` such that `Q ∪ S` is a
  chamber of `R` in `a`, `HD.N (Q ∪ S)` is the group of `F`-points of the
  dynamic unipotent subgroup of the combination
  `ψ = Dynamic.cocharacterCombination χ_ν τ _ n` (the cocharacter
  `t ↦ χ_ν(t)ⁿ τ(t)`), and `P(ψ) ≤ P(χ_ν)`, `U(χ_ν) ≤ U(ψ)`. Proof: for large
  `n` the vector of `n • ν + ν'` is `R`-regular with chamber `Q ∪ S`
  (`GMFamily.exists_regular_add_nsmul`, which uses the negation closure, and
  `FLv.face`); the cocharacter of `n • ν + ν'` is `ψ`
  (`groupHom_zsmul_add_comp`), so `RealizesUnipotent` identifies
  `HD.N (Q ∪ S)`; for large `n` the parabolic and unipotent inclusions hold by
  `Dynamic.exists_dominant_inclusions`.
- `groupHom_comp_comp`: the cocharacter `ν ≫ f` followed by `j` is the
  cocharacter `ν` followed by `f` and `j`.
- `ofAut_refl_ad_one`: in the twisted space of the identity automorphism,
  `ad 1` is the identity.

## The theorem `leviFaceHeight_of`

Given the data of `LeviFaceHeightStatement`, the proof proceeds as follows.

1. `R` is closed under negation: `D` is connected reductive
   (`CentralizerModel.isConnectedReductive`), so `h2` applies to `i₀` and
   `RootRealization.neg_mem` transfers the negation closure to `R`.
2. By `h1` and `CentralizerLevi.exists_integral_cocharacter`, `χ_ν` is the
   generic fibre of a cocharacter `χ` of `K_η`; `FaceLevi.exists_model` gives a
   reductive model `Z` of `L_Q` whose integral points are the points of `L_Q(F)`
   integral in `D`. The inclusion `incl` is a closed subgroup and injective on
   `F`-points, with image the `F`-points of `Z(χ_ν)` (`FLv.represents`).
   Since `L.l ≫ L.p = FLv.rL ≫ incl` (`FLv.inLevi`), `incl ∘ rL = HD.embedM` on
   points.
3. The height data on `L_Q` (`TwistedHeightData` for `L_Q`, the unit `UL`, the
   Levi `L.R`, the roots `leviRoots R Q` and the space `a`): ambient model `Z`;
   Levi model, projection, pairing, separation, evaluation and `θ` those of
   `HD`; Levi embedding `rationalPoints.map FLv.rL`, injective because its
   composite with `incl` is `HD.embedM`; for a chamber `S` of `leviRoots R Q`,
   `N S` is the preimage under `incl` of `HD.N (Q ∪ S)`. The level conditions
   follow from `UL.K = UD.K ∩ L_Q(F)`, `UD.K = K_η` and the description of the
   integral points of `Z`; the twist condition from `HD.θ = id` and `UL.origin = 1`
   (`ofAut_refl_ad_one`). Normalization and integrality on `N S` are those of
   `HD` at the chamber `Q ∪ S` of `R` (`exists_refinement`).
4. Iwasawa factorization on `L_Q` at a chamber `S`: choose `ν'` with chamber
   `S` (`exists_regular_of_mem_parabolics`) and `n` as in `exists_refinement`.
   For `g ∈ L_Q(F)` factor `incl g = u · e · k` with `HD` at `Q ∪ S`
   (`u ∈ U(ψ)(F)`, `e = HD.embedM r`, `k ∈ K_η`). By
   `Dynamic.unipotent_combination_eq_inter_mul`,
   `U(ψ)(F) = (Z(χ_ν) ∩ U(τ))(F) · U(χ_ν)(F)`, so `u = u₁ u₂`. The element `e`
   lies in `Z(χ_ν)`, hence `w = e⁻¹ u₂ e ∈ U(χ_ν)(F)`
   (`Dynamic.conj_mem_unipotent`, `Dynamic.centralizer_le_parabolic`). Put
   `y = (u₁ e)⁻¹ · incl g ∈ Z(χ_ν)(F)`; then `w⁻¹ y = k` is integral, and
   `IntegralModel.mem_integralPoints_of_unipotent_mul` (applied to the
   integral cocharacter `χ` with generic fibre `χ_ν`) shows that `y` is
   integral. Writing `u₁ = incl u₁'` and `y = incl y'`, injectivity of `incl`
   gives `g = u₁' · rL r · y'`, with `incl u₁' ∈ Z(χ_ν) ∩ U(ψ)`
   (`Dynamic.centralizer_inf_unipotent_combination`), so `u₁' ∈ N S`, and
   `y' ∈ UL.K`.
5. The `LeviFaceHeightData`: `j = rationalPoints.map incl`, `N` the
   `F`-points of `U(χ_ν)`. Levels and the embedding condition follow from
   step 2, the Levi heights agree because projection and Levi are those of `HD`,
   `N` is normalized by `incl(L_Q(F)) ⊆ Z(χ_ν)(F) ⊆ P(χ_ν)(F)`
   (`Dynamic.conj_mem_unipotent`), and for `v ∈ N S` and `u ∈ U(χ_ν)(F)`,
   `incl v · u ∈ HD.N (Q ∪ S) = U(ψ)(F)` since `U(χ_ν) ≤ U(ψ)`.
6. `IsActual`: the first five clauses hold by construction and the hypotheses
   on `HD` (`HD.θ = id`, `RealizesPairing`). For the last, let `ν'` be regular
   for `leviRoots R Q`. By `exists_refinement`, `N S` is the preimage of
   `U(ψ)(F)`; by `Dynamic.unipotent_eq_comap_of_isClosedSubgroup`, the
   `F`-points of the dynamic unipotent subgroup of `ν' ≫ V.fM ≫ FLv.rL` are the
   preimage of `U(τ)(F)`, using `FLv.inLevi` and `V.inLevi` to identify the
   cocharacter in `D` with `τ`. On the image of `incl`, which lies in `Z(χ_ν)`,
   membership in `U(ψ)` and in `U(τ)` agree by
   `Dynamic.centralizer_inf_unipotent_combination`.

The elaboration of `leviFaceHeight_of` exceeds the default heartbeat limit and
runs with `maxHeartbeats 1000000`.

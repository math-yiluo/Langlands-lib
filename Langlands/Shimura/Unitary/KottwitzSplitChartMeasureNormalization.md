# The hyperspecial levels and their Haar measures in product coordinates

Let `c` be an unramified chart of size `r + 1` above a prime `p` at which every place of `E`
splits in `K`, and `D` a test datum with unramified extension `L`. In the coordinates
`baseCoordinates : G(ℚ_p) ≃ₜ* Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)` and
`extensionCoordinates : G(L) ≃ₜ* Π_{w upper} GL_{r+1}(K_w ⊗[ℚ_p] L) × GL_1(L)` (module
`KottwitzSplitChartCoordinates`), the hyperspecial level `c.level` and the extension level
`D.extensionSubgroup` become products of spherical subgroups. This module proves these
descriptions. It also shows that the Haar measures normalized by the levels are the transported
products of the normalized spherical Haar measures `sphericalHaar` used by the fundamental lemma.

## A normalization lemma

`eq_map_symm_of_measure_eq_one`: let `ψ : G ≃ₜ* P` be an isomorphism of topological groups, with
`G` locally compact, Hausdorff and second countable. Let `mG` be a Haar measure on `G` with
`mG(J) = 1` for a measurable set `J`, and `Q` a Haar measure on `P` with `Q(ψ(J)) = 1`. Then
`mG = (ψ⁻¹)_* Q`. By uniqueness of Haar measure, `mG` is a scalar multiple of `(ψ⁻¹)_* Q`
(`Measure.isMulLeftInvariant_eq_smul`). Evaluating at `J` shows that the scalar is one.

## The base group

- `rational_mem_integers_iff`, `baseEmbedding_mem_geometricIntegers_iff`: an element of `ℚ_p` is
  integral for its canonical data exactly when its image in `ℚ̄_p` is integral
  (`norm_padicAlgHom_eq`).
- `baseCoordinates_mem_level_iff`: given a geometric chart `C`, a point lies in `c.level` exactly
  when its components at the upper places lie in the spherical subgroups `GL_{r+1}(O_{K_w})`
  (`Correspondence.sphericalSubgroup`) and its multiplier coordinate in `GL_1(ℤ_p)`. This is
  `mem_level_iff_upper` with the integers of `K_w` identified through the chosen place
  embedding (`mem_splitPlaceField_integers_iff`, `placeLabelAlgHom_mem_iff`).
- `baseProductHaar`: the product of the measures `sphericalHaar (splitPlaceField w) r` over the
  upper places and `sphericalHaar` of `ℚ_p` in rank one.
  `map_baseCoordinates_symm_level`: its transport gives `c.level` volume one, when the level is
  open. `eq_map_baseCoordinates_symm`: every Haar measure giving `c.level` volume one is this
  transport.

## The extension group

- `forall_factor_mem_iff_cyclicCoordinates`: on one factor `K_w ⊗ L`, with twisted coordinates
  `cc : K_w ⊗ L ≃ (L'_w)^{m+1}` in the factor field (module `KottwitzSplitChartFactorConcordance`)
  and their shift and wrap relations, consider the entries of `x` and `x⁻¹ ∈ GL_{r+1}(K_w ⊗ L)`.
  All their Frobenius translates map to integers of `ℚ̄_p` under `factorTensorEmbedding` exactly
  when every coordinate `κ(x)_i` lies in the spherical subgroup of `L'_w`, where
  `κ = cyclicProductGLCoordinates cc`. This combines `forall_factorTensorEmbedding_mem_iff`
  (module `KottwitzSplitChartExtensionLevel`) with `cyclicProductGLCoordinates_apply_apply`.
- `SplitFactorData D w e`: the data that `exists_factorCoordinates_concordance` provides on one
  factor, packaged as a structure. They are the twisted coordinates; a generator `τ` of
  `Gal(L'_w / K_w)` with `(m + 1) d = [L : ℚ_p]`, namely the automorphism of the factor field
  induced by the `(m + 1)`-st power of the tensor Frobenius on the chosen field factor (it is
  characterized by the coordinate formula and the wrap relation, and need not be the relative
  Frobenius of `L'_w` over `K_w`); the shift and wrap relations; continuity; and the
  concordance of the fundamental lemma. `nonempty_splitFactorData`: such data exist when `K` is
  unramified at `p` and `e` detects integrality.
- `map_cyclicCoordinates_symm_level`: the transport `(κ⁻¹)_*` of the product of the measures
  `sphericalHaar` of the factor field gives `κ⁻¹(Π_i GL_{r+1}(O_{L'_w}))` volume one.
- `multiplierFactor_mem_sphericalSubgroup_iff`: the multiplier coordinate lies in `GL_1(O_L)`
  exactly when the images in `ℚ̄_p` of the multipliers of `δ` and `δ⁻¹` are integral
  (`extension_mem_integers_iff`).
- `mem_extensionSubgroup_iff_factorCoordinates`: fix factor data `F w` for the chosen place
  embeddings `placeLabelAlgHom`. A point `δ` lies in `D.extensionSubgroup` exactly when all
  twisted coordinates of its upper components lie in the spherical subgroups of the factor
  fields and its multiplier coordinate lies in `GL_1(O_L)`. This is `mem_extensionSubgroup_iff`
  (module `KottwitzSplitChartExtensionLevel`) combined with the two previous items.
- `extensionCoordinates_symm_preimage_level`: the same description as an equality of sets, for
  the preimage of the extension level under the inverse coordinates.
- `eq_map_extensionCoordinates_symm`: let `μ_w` be Haar measures on the factors giving the factor
  sets `κ_w⁻¹(Π_i GL_{r+1}(O_{L'_w}))` volume one, and `μ₁` a Haar measure on `GL_1(L)` giving
  `GL_1(O_L)` volume one. Then every Haar measure on `G(L)` giving the open extension level
  volume one is the transport of the product of the `μ_w` and `μ₁`. The proof applies
  `eq_map_symm_of_measure_eq_one`. Second countability of the factors comes from their module
  topologies and `Langlands.Automorphic.generalLinear_secondCountableTopology`.

## Sources

The module follows no specific published proof. The spherical subgroups and their normalized
Haar measures are those of the Library's spherical Hecke algebras (`sphericalHaar`,
`sphericalHaar_self`). The descriptions of the levels follow from the Library's
`integralLevel` and `UnramifiedChart.level`, through the modules named above.

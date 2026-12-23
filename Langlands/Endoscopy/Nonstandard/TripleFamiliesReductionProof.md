# Matched measure families from transversals, orbit measures and centralizers

Module `Langlands.Endoscopy.Nonstandard.TripleFamiliesReductionProof` proves
`Langlands.Endoscopy.Nonstandard.TripleFamiliesReductionStatement` as the theorem
`tripleFamiliesReduction`. It assumes `LieKernel.ToralRepsStatement`,
`OrbitMeasuresExistStatement` and `IdentifiedCentralizersStatement`, and derives
`TripleMatchedFamiliesStatement`.

## Auxiliary results

- `LeviTriple.toralRegular_lieMap`: if `X` is regular (`ToralRegular X`), so is
  `T.lieMap X`. By `Weighted.exists_matching_lines`, some bijection `σ` of root
  indices matches the rational root lines of the two data. By
  `Weighted.toralTransport_zero_iff`, `X` vanishes on the root `σ j` exactly
  when `T.lieMap X` vanishes on the root `j`.
- `continuous_centralizerLie`: every `F`-linear map between rational centralizers
  `centralizerLie A Y → centralizerLie B Z` is continuous. The centralizers carry
  the subspace topology of the module topology on the rational Lie algebras. The
  composite with the inclusion into `B.lie` extends to an `F`-linear map on all of
  `A.lie` (`LinearMap.exists_extend`). That extension is continuous for the
  module topology (`IsModuleTopology.continuous_of_linearMap`).
- `centralizerHomeomorph` turns a linear isomorphism of centralizers into a
  topological additive isomorphism. Then `measurable_centralizerLie` and
  `isAddHaarMeasure_map_centralizerLie` show that such an isomorphism is
  measurable and carries additive Haar measures to additive Haar measures
  (`ContinuousAddEquiv.isAddHaarMeasure_map`).

## Proof of `tripleFamiliesReduction`

Let `T` be a nonstandard triple, let `dg` and `dh` be ambient Haar measures, and
let `X` be regular with both rational classes nonempty.

1. `T.lieMap X` is regular. `LieKernel.ToralRepsStatement` gives finite
   transversals `Yᵢ` of the class of `X` and `Zⱼ` of the class of `T.lieMap X`.
   By `DiagramLieCoverTorus.mem_iff_vec`, membership in a stable toral class
   gives conjugators `gᵢ`, `hⱼ` with `AtTorus A gᵢ Yᵢ X` and
   `AtTorus B hⱼ Zⱼ (T.lieMap X)`. The classes are nonempty, so the transversals
   have reference indices `i₀` and `j₀`.
2. `IdentifiedCentralizersStatement` gives, for all `i` and `j`, an isomorphism
   `eᵢⱼ` of centralizers adapted to `gᵢ` and `hⱼ`.
3. Let `ρ` be the centralizer Lie measure of some orbit measures at `Yᵢ₀`; these
   exist by the first part of `OrbitMeasuresExistStatement`. Put
   `κ = ρ.map eᵢ₀ⱼ₀`. At `Yᵢ` take orbit measures with Lie measure
   `κ.map eᵢⱼ₀⁻¹`, and at `Zⱼ` orbit measures with Lie measure `ρ.map eᵢ₀ⱼ`.
   These exist by the second part of `OrbitMeasuresExistStatement`, because
   these measures are additive Haar measures.
4. For the pair `(i, j)` use the composite `cᵢⱼ = eᵢ₀ⱼ ∘ eᵢ₀ⱼ₀⁻¹ ∘ eᵢⱼ₀` with the
   conjugators `gᵢ` and `hⱼ`. Take a centralizer direction `V` at `Yᵢ` and a
   toral point `U` with `AtTorus A gᵢ V U`. The two-sided property of `eᵢⱼ₀`
   gives `AtTorus B hⱼ₀ (eᵢⱼ₀ V) (T.lieMap U)`. Read backwards, that of `eᵢ₀ⱼ₀`
   gives `AtTorus A gᵢ₀ V' U` for `V' = eᵢ₀ⱼ₀⁻¹ (eᵢⱼ₀ V)`. That of `eᵢ₀ⱼ` then
   gives `AtTorus B hⱼ (cᵢⱼ V) (T.lieMap U)`. Hence
   `LeviTriple.IdentifiesCentralizers` holds for `cᵢⱼ`.
5. By `Measure.map_map`, the image of `κ.map eᵢⱼ₀⁻¹` under `cᵢⱼ` is
   `ρ.map (eᵢ₀ⱼ ∘ eᵢ₀ⱼ₀⁻¹ ∘ eᵢ₀ⱼ₀) = ρ.map eᵢ₀ⱼ`. So the two families satisfy
   `LeviTriple.MatchedMeasures`.

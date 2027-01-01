# A base for a rational Levi from the schematic closure

Let `G₀ : C.Base v₀` be a special base for a chart `C` and let `L` be a rational Levi chart restricting `C` along `l : L.G ⟶ C.G`. Under the hypotheses of `LeviBaseStatement` in `FacetLeviBase`, we seek a base `L₀ : L.Base v₀` whose integral points are the preimage under `rationalPoints.map l` of the integral points of `G₀.model`. The three fields of `Chart.Base` in `FacetBase` specify an integral model, speciality `L.Special v₀`, and the equality of its integral points with the full fixer `L.Fixes v₀`. This file builds the model and assembles the three fields.

## The model

`Chart.Base.exists_restrict` takes `G₀ : C.Base v₀`, a restriction `C.Restricts L s l`, speciality `L.Special v₀`, and the fixer identity `L.Fixes v₀ g ↔ C.Fixes v₀ (rationalPoints.map l g)` for every rational point `g` of `L.G`. It returns `L₀ : L.Base v₀` with `L₀.model.integralPoints = G₀.model.integralPoints.comap (rationalPoints.map l)`.

The ring `𝒪[F]` is a discrete valuation ring with fraction field `F`, and `l` is a closed immersion by `Chart.Restricts.closed`. So `integralModelSchematicClosure` (`GroupScheme.IntegralModel.SchematicClosureProof`) gives an integral model `M` of `L.G` with a morphism `φ` into `G₀.model` that is a schematic closure of `l`. By `Hom.IsSchematicClosure.integralPoints_eq_comap`, the integral points of `M` are the rational points of `L.G` whose image is integral in `G₀.model`. This is the required equality.

For the field `points` of `L₀`, a rational point `g` of `L.G` is integral in `M` exactly when `rationalPoints.map l g` is integral in `G₀.model`. By `G₀.points` this holds exactly when `C.Fixes v₀ (rationalPoints.map l g)`, and by the fixer identity exactly when `L.Fixes v₀ g`. Conversely, the fixer identity is necessary. If `L₀` has the required integral points, then `L₀.points` and `G₀.points` give `L.Fixes v₀ g ↔ C.Fixes v₀ (rationalPoints.map l g)`, as in `Chart.fixes_iff_of_leviBase` in `FacetLeviBase`.

## Assembly

`leviBase_of_special_of_inclusion` proves `LeviBaseStatement` from `LeviSpecialStatement` (`FacetLeviSpecial`) and `LeviInclusionStatement` (`FacetLeviInclusion`), in the same universes. The proof takes `G₀` and all the other hypotheses of `LeviBaseStatement`.

- `LeviSpecialStatement`, applied to the same hypotheses and the base `⟨G₀⟩`, gives `L.Special v₀`.
- For the fixer identity, `LeviInclusionStatement` at the position `v₀` gives `L.Fixes v₀ g → C.Fixes v₀ (rationalPoints.map l g)`. The converse is `Chart.Restricts.fixes_of_map` of `FacetLeviInclusion`, which holds for every chart restriction.
- `Chart.Base.exists_restrict` then produces `L₀`.

The two inputs separate inheritance of speciality by a rational Levi containing the apartment torus from the inclusion of the Levi's full fixer in the ambient full fixer. `FacetLeviSpecial` explains the special point condition in Bruhat–Tits theory. `FacetLeviInclusion` describes the fixer identity used in the parabolic calculation.

`leviBase_of_special` supplies the fixer inclusion using the motion of a full-rank subsystem. The theorems `subsystemBounds` (`FacetSubsystemBoundsProof`) and `restrictedHeightStatement` (`FacetRestrictedHeightProof`) give `FacetExtensionStatement` by `facetExtension_of_pieces`. Taking both positions equal to `v₀` identifies motion with fixing `v₀`. This is the specialization `leviInclusion_of_facetExtension` in `FacetLeviInclusion`.

Finally, `leviSpecialStatement` from `FacetLeviSpecialProof` transfers speciality to `L` using the ambient root reflections. Applying `leviBase_of_special` to this theorem gives `leviBaseStatement`. Thus the schematic closure yields a special base for `L` with exactly the prescribed integral points.

# Locality on the base of the direct-image comparison for relative projective space

Let `Y` be a complex scheme (an object of `Over (Spec ℂ)`) that is reduced and locally of
finite type over `ℂ`, and let `π : ℙⁿ_Y ⟶ Y` be the projection
`complexProjectiveSpaceProjection n Y` from relative projective space
`complexProjectiveSpace n Y`. For an open `U ⊆ Y` (`U : Y.left.Opens`), the complex scheme
`Over.mk (U.ι ≫ Y.hom)` is `U` with the structure map `U ⟶ Y ⟶ Spec ℂ`. Its projective space
`ℙⁿ_U` maps to `ℙⁿ_Y` by `projectiveSpaceOverMap n U.ι`, the base change of the inclusion
`U.ι : U ⟶ Y`. The restriction of a module `F` on `ℙⁿ_Y` to `ℙⁿ_U` is its pullback
`(Scheme.Modules.pullback (projectiveSpaceOverMap n U.ι)).obj F` along this map.

`ProjectiveSpaceComparisonLocalizationStatement` asserts the following for every such `Y`,
every `n : ℕ` and every module `F` on `ℙⁿ_Y`. Suppose that for every affine open `U ⊆ Y` the
component at the restriction of `F` to `ℙⁿ_U` of the direct-image comparison for
`ℙⁿ_U ⟶ U` is an isomorphism. Then the component at `F` of
`complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)`,
`(π_* F)ᵃⁿ ⟶ πᵃⁿ_* (Fᵃⁿ)`, is an isomorphism. No coherence is assumed of `F`. This file
states the assertion and does not prove it.

## Mathematical origin

The comparison at `F` is a morphism of sheaves on `Y(ℂ)`, and a morphism of sheaves is an
isomorphism when its restrictions to the members of an open cover are. For an open `U ⊆ Y`,
`U(ℂ)` is an open subset of `Y(ℂ)`, and the sets `U(ℂ)` with `U` affine cover `Y(ℂ)`, because
the affine opens cover `Y`. It remains to identify the restriction of the comparison to
`U(ℂ)` with the comparison for `ℙⁿ_U ⟶ U` at the restriction of `F`. The square formed by
`ℙⁿ_U ⟶ ℙⁿ_Y`, `U ⟶ Y` and the two projections is cartesian
(`isPullback_projectiveSpaceOverMap`), so `ℙⁿ_U ⟶ ℙⁿ_Y` identifies `ℙⁿ_U` with the open
subscheme `π⁻¹(U)` of `ℙⁿ_Y`. Restriction to an open set commutes with direct images:
`(π_* F)|_U` is the direct image of `F|_{π⁻¹(U)}` along `π⁻¹(U) ⟶ U`, and likewise on the
analytic side over `U(ℂ)`. Analytification commutes with pullback along `U ⟶ Y`, which is
restriction to `U(ℂ)`. The comparison is compatible with these identifications.

The statement reduces degree-zero relative GAGA for `π`
(`ProjectiveSpaceModuleDirectImageComparisonStatement`) to the case of an affine base, where
`ℙⁿ_Y` carries the ample twisting sheaf and coherent modules have presentations by sums of
twists.

## Sources

The statement is an auxiliary locality lemma derived above; it has no single literature
locator.

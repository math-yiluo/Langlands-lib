# Reduction of the projective comparison to two cases

`projectiveModuleDirectImageComparison_of_closedImmersion_of_projectiveSpace` proves
`ProjectiveModuleDirectImageComparisonStatement` from two hypotheses:

- `ClosedImmersionModuleDirectImageComparisonStatement`, the comparison for closed
  immersions with reduced source into `ℂ`-schemes locally of finite type;
- `ProjectiveSpaceModuleDirectImageComparisonStatement`, the comparison for the projection
  `ℙⁿ_Y ⟶ Y` over a reduced `ℂ`-scheme `Y` locally of finite type.

This is the first step of the proof of SGA 1, Exposé XII, Théorème 4.2, case 1 (printed
p. 248, PDF p. 264): one reduces to the case where `X` is a projective space `ℙʳ_Y`. It is
also the reduction in Serre, *Géométrie algébrique et géométrie analytique*, n° 13
(printed p. 20, PDF p. 21), from a projective variety to projective space by extension by
zero.

## Proof

Let `f : X ⟶ Y` be H-projective with `X` and `Y` reduced and locally of finite type over
`ℂ`, and let `F` be a coherent module on `X`. By `IsProjectiveMorphism`, there is a closed
immersion `i : X.left ⟶ projectiveSpaceOver n Y.left` with `i ≫ π = f.left`. Then `i` is a
morphism `i'` over `Spec ℂ` into `complexProjectiveSpace n Y`, and
`f = i' ≫ complexProjectiveSpaceProjection n Y`.

The scheme `ℙⁿ_Y` is locally of finite type over `ℂ`, because the projection is proper
(`isProper_projectiveSpaceOver`). Hence it is locally Noetherian. The first hypothesis gives
the comparison for `i'` at `F`. The direct image `i_* F` is coherent
(`isCoherent_pushforward_of_isClosedImmersion`). So the second hypothesis gives the
comparison for the projection at `i_* F`. Then
`isIso_complexModuleDirectImageComparison_comp_app` gives the comparison for `f` at `F`.

A. Grothendieck et al., *Revêtements étales et groupe fondamental*, SGA 1, Exposé XII,
§4. Literature ID `sga1-arxiv-math-0206203v2`. J.-P. Serre, *Géométrie algébrique et
géométrie analytique*, Ann. Inst. Fourier 6 (1956), 1–42. Literature ID `serre-1956-gaga`.

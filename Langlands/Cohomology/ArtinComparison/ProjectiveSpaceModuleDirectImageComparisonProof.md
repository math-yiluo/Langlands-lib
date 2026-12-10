# Degree-zero relative GAGA for the projection of projective space

This module proves `ProjectiveSpaceModuleDirectImageComparisonStatement` as the theorem
`projectiveSpaceModuleDirectImageComparison`.

For a complex scheme `Y` that is reduced and locally of finite type, `n : ℕ` and a coherent
module `F` on `ℙⁿ_Y`, the statement says that the comparison morphism
`complexModuleDirectImageComparison (complexProjectiveSpaceProjection n Y)` is invertible at
`F`: `(π_* F)ᵃⁿ ≅ πᵃⁿ_* (Fᵃⁿ)`. This is the degree-zero case of SGA 1, Exposé XII,
Théorème 4.2 (`sga1-arxiv-math-0206203v2`, printed p. 248) for the projection `ℙⁿ_Y ⟶ Y`. The
absolute case `Y = Spec ℂ` is Serre's GAGA, n° 12, Théorème 1 (`serre-1956-gaga`, printed
p. 19), proved for projective space in n° 13.

## The proof

The theorem applies the reduction `projectiveSpaceModuleDirectImageComparison_of_reductions`
(module `Langlands.Cohomology.ArtinComparison.ProjectiveSpaceComparisonReduction`) to five
Library theorems, one for each of its hypotheses:

- `projectiveSpaceTwistComparison` (module `...ProjectiveSpaceTwistComparisonProof`) proves
  `ProjectiveSpaceTwistComparisonStatement`: over an affine base the comparison is invertible at
  the twisting sheaves `𝒪(d)`;
- `complexModuleAnalytificationPreservesMono` (module `...ComplexModuleAnalytificationMonoProof`)
  proves `ComplexModuleAnalytificationPreservesMonoStatement`: analytification of modules
  preserves monomorphisms;
- `ProjectiveSpaceAnalyticTwistEpiStatement` (over an affine base, the analytic direct image of
  a high twist of an epimorphism of coherent modules is an epimorphism) is obtained from the
  reduction `projectiveSpaceAnalyticTwistEpi_of_cech` (module
  `...ProjectiveSpaceAnalyticTwistEpiReduction`), applied to
  `complexModuleAnalytificationPreservesMono`, to `complexAffineSectionLifting` (module
  `...ComplexAffineSectionLiftingProof`; Cartan's Theorem B in the form of local lifting of
  analytic sections over affine opens) and to `projectiveSpaceTwistCechExact` (module
  `...ProjectiveSpaceTwistCechExactProof`; local Čech exactness of the analytic twisting
  sheaves);
- `projectiveSpaceTwistEmbedding` (module `...ProjectiveSpaceTwistEmbeddingProof`), at universe
  `0`, proves `ProjectiveSpaceTwistEmbeddingStatement`: every module on `ℙⁿ_S` embeds into a
  finite direct sum of copies of a twist `F(k)`;
- `projectiveSpaceComparisonLocalization` (module `...ProjectiveSpaceComparisonLocalizationProof`)
  proves `ProjectiveSpaceComparisonLocalizationStatement`: the comparison is invertible at `F`
  once it is invertible over every affine open of `Y`.

All modules named here lie in `Langlands.Cohomology.ArtinComparison`. The theorem depends only
on the axioms `propext`, `Classical.choice` and `Quot.sound`.

# Proof of the analytic twist epimorphism statement on `ℙⁿ_Y`

This module proves `ProjectiveSpaceAnalyticTwistEpiStatement` (module
`ProjectiveSpaceAnalyticTwistEpi`) as the theorem
`Langlands.Cohomology.ArtinComparison.projectiveSpaceAnalyticTwistEpi`.

## Statement

Let `Y` be a complex scheme that is affine, reduced and locally of finite type over `ℂ`, and
let `π : ℙⁿ_Y ⟶ Y` be the projection `complexProjectiveSpaceProjection n Y`. For every
epimorphism `p : G ⟶ F` of coherent modules on `ℙⁿ_Y` there is `k₀ : ℤ` such that, for every
`k ≥ k₀`, the morphism `πᵃⁿ_* (p(k)ᵃⁿ)` of sheaves of holomorphic modules on `Y(ℂ)` is an
epimorphism. Here `p(k)` is the twist of `p` by the `k`-th tensor power of `𝒪(1)`, `ᵃⁿ` is
`complexModuleAnalytification` and `πᵃⁿ_*` is `complexModulePushforward`.

## Proof

The theorem `projectiveSpaceAnalyticTwistEpi_of_cech` (module
`ProjectiveSpaceAnalyticTwistEpiReduction`) derives the statement from three hypotheses. The
proof applies it to the following Library theorems:

- `complexModuleAnalytificationPreservesMono` (module `ComplexModuleAnalytificationMonoProof`)
  proves `ComplexModuleAnalytificationPreservesMonoStatement`: on a reduced complex scheme
  locally of finite type, analytification of modules preserves monomorphisms. Its proof shows
  that the analytification map is flat.
- `complexAffineSectionLifting` (module `ComplexAffineSectionLiftingProof`) proves
  `ComplexAffineSectionLiftingStatement`. For an epimorphism of coherent modules and an affine
  open `U` of a reduced complex scheme over an affine base, sections of the analytification
  over `U(ℂ) ∩ (fᵃⁿ)⁻¹(V)` lift locally over the base. The proof derives this from the
  section-lifting form of Cartan's Theorem B on polydiscs, `complexCartanPolydiscSectionLifting`.
- `projectiveSpaceTwistCechExact` (module `ProjectiveSpaceTwistCechExactProof`) proves
  `ProjectiveSpaceTwistCechExactStatement`. For `d ≥ 0`, the Čech complexes of `𝒪(d)ᵃⁿ` for the
  cover of `ℙⁿ_Y(ℂ)` by the complex points of the standard opens `D₊(xᵢ)` are exact in positive
  degrees, locally over `Y(ℂ)`.

The reduction itself is a Čech dévissage. It runs a descending induction on the Čech degree,
using resolutions of a coherent module by finite sums of the twists `𝒪(-d)`, `d ≥ 0`. The
result is that for every coherent `K` the analytic twists `K(k)ᵃⁿ` with `k` large are locally
Čech exact in positive degrees. For the kernel `K` of `p` this exactness in Čech degree `1`,
together with the gluing of sections over the standard cover, makes `πᵃⁿ_* (p(k)ᵃⁿ)` locally
surjective. The theorem `Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective` then gives
an epimorphism.

## Relation to the literature

SGA 1, Exposé XII, §4 derives the statement from the comparison theorem `Théorème 4.2` for the
first higher direct image together with Serre vanishing, as recalled in the Markdown of
`ProjectiveSpaceAnalyticTwistEpi`. The proof here does not use analytic higher direct images. It
replaces them with Čech cochains for the standard cover of `ℙⁿ_Y(ℂ)`, whose finite
intersections are complex points of affine opens. Theorem B on those pieces then enters through
the section-lifting statement above, and the Laurent computation for `𝒪(d)` (Serre,
*Géométrie algébrique et géométrie analytique*, n° 13, footnote (4) to Lemme 4, for `𝒪` on
`ℙⁿ(ℂ)`) enters through the local Čech exactness of the twists. The descending induction with
resolutions by sums of twists is derived for this Library; the Markdown of
`ProjectiveSpaceAnalyticTwistEpiReduction` describes its steps.

## Sources

- A. Grothendieck et al., *Revêtements étales et groupe fondamental* (SGA 1), Exposé XII, §4,
  Théorème 4.2, literature ID `sga1-arxiv-math-0206203v2`.
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956),
  n° 13, literature ID `serre-1956-gaga`.
- H. Cartan, Séminaire Henri Cartan 4 (1951/52), Exposé 18, literature ID
  `cartan-1951-52-seminaire-expose-18-stein`.

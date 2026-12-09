# Reduction of the analytic twist epimorphism statement to Theorem B inputs

`projectiveSpaceAnalyticTwistEpi_of_cech` proves `ProjectiveSpaceAnalyticTwistEpiStatement` from
three statements:

- `ComplexModuleAnalytificationPreservesMonoStatement`: on a reduced complex scheme locally of
  finite type, analytification of modules preserves monomorphisms;
- `ComplexAffineSectionLiftingStatement`: Theorem B lifting of analytic sections over affine
  opens, locally over the base;
- `ProjectiveSpaceTwistCechExactStatement`: local exactness in positive degrees of the Čech
  complexes of `𝒪(d)ᵃⁿ`, `d ≥ 0`, for the standard cover of `ℙⁿ_Y(ℂ)`.

The proof follows Serre's proof of GAGA, Théorème 1 (*Géométrie algébrique et géométrie
analytique*, n° 13, printed pp. 20–22), in the relative form of Grothendieck, SGA 1, Exposé XII,
proof of Théorème 4.2, case 1) (printed p. 248). Instead of comparing cohomology groups, it
proves vanishing of Čech cohomology locally over `Yᵃⁿ`. This is expressed by
`IsLocallyCechExact` from `Langlands.Cohomology.ArtinComparison.LocalCechExactness`, for the
cover of `ℙⁿ_Y(ℂ)` by the opens `D₊(xᵢ)(ℂ)` of
`Langlands.Cohomology.ArtinComparison.ProjectiveSpaceStandardCover`.

## Auxiliary results

- `sheafOfModules_sections_exact`: an exact sequence `A ⟶ B ⟶ C` of sheaves of modules with
  `A ⟶ B` mono is left exact on the sections over every open. Evaluation of sections preserves
  kernels.
- `additive_complexModuleAnalytification`: analytification is additive, being a left adjoint
  (`complexModuleAnalytificationAdjunction`).
- `analyticSections_exact`: if analytification preserves monomorphisms, it carries a short exact
  sequence of modules to one that is left exact on sections. A left adjoint preserves
  cokernels, hence exactness at the middle term together with the epimorphism.
- On `ℙⁿ_Y` with `Y` affine, reduced and locally of finite type:
  - `isReduced_complexProjectiveSpace`: `ℙⁿ_Y` is reduced, since it is smooth over `Y`;
  - `locallyOfFiniteType_complexProjectiveSpace`, `isLocallyNoetherian_complexProjectiveSpace`;
  - `isInvertibleModule_complexProjectiveSpace`: `𝒪(1)` is invertible.
- `projectiveSpaceTwist Y n k` is the twist `M ↦ M(k)`, that is
  `twistFunctor (projectiveSpaceTwistingSheaf n Y.left) k` on the modules of
  `(complexProjectiveSpace n Y).left`. It is additive, exact on short exact sequences
  (`shortExact_map_projectiveSpaceTwist`) and preserves coherence
  (`isCoherent_projectiveSpaceTwist_obj`, from `isCoherent_twistFunctor_obj`).
- `IsAnalyticCechExact Y n M q` abbreviates `IsLocallyCechExact` with parameter `q`, relative to
  `ℙⁿ_Y(ℂ) ⟶ Yᵃⁿ` and the standard cover, of the abelian presheaf underlying `Mᵃⁿ`. Parameter `q`
  means local exactness of the Čech complexes in Čech degree `q + 1`: cocycles of degree `q + 1`
  are locally over `Yᵃⁿ` coboundaries of cochains of degree `q`. Below, "parameter `m`" always
  refers to Čech degree `m + 1`.

## Steps of the proof

1. **Sums.** `isAnalyticCechExact_of_sum` shows that `IsAnalyticCechExact` of the twists passes
   to a retract of a finite family of modules, through `isLocallyCechExact_of_retract`.
2. **Twisting sheaves.** `isAnalyticCechExact_twist_tensorPowModule` uses the isomorphism
   `tensorPowModuleAddIso` between `𝒪(d)(k)` and `𝒪(d + k)`, for integers `d` and `k`. With
   `ProjectiveSpaceTwistCechExactStatement`, it shows that `𝒪(d)(k)ᵃⁿ` satisfies
   `IsAnalyticCechExact` for every parameter, that is, it is locally Čech exact in every positive
   Čech degree, when `0 ≤ d + k`.
3. **Lifting.** `cechLiftsLocally_analyticSections` lets Čech cochains of every degree lift
   locally along `pᵃⁿ` for an epimorphism `p` of coherent modules. Each finite intersection of
   standard opens is affine (`isAffineOpen_iInf_projectiveSpaceStandardOpen`), and its complex
   points are the intersection of the `D₊(xᵢ)(ℂ)` (`complexZariskiOpen_iInf`). So
   `ComplexAffineSectionLiftingStatement` for the projection applies to it, and
   `cechLiftsLocally_of_isLocallySurjective` combines these.
4. **Left exactness.** `analyticTwistSections_exact`: by
   `ComplexModuleAnalytificationPreservesMonoStatement`, the twisted analytic sections of a
   short exact sequence of modules are left exact on every open.
5. **Large parameters.** `isAnalyticCechExact_of_le` shows that for `m ≥ n` every module
   satisfies `IsAnalyticCechExact` with parameter `m`. Čech degree `m + 1` is above `n`, and the
   cover has `n + 1` members, so there are no cochains of that degree.
6. **Dévissage.** `exists_isAnalyticCechExact_step` proves the following. Suppose that, for every
   coherent `K`, the twists `K(k)ᵃⁿ` with `k` large satisfy `IsAnalyticCechExact` with parameter
   `m + 1` (Čech degree `m + 2`). Then the same holds with parameter `m` (Čech degree `m + 1`).
   Let `K` be coherent.
   - Since `𝒪(1)` is ample (`Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf`),
     `Stacks.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple` gives a short exact
     sequence `0 ⟶ K' ⟶ E ⟶ K ⟶ 0`. Here `E` is isomorphic to a finite biproduct of modules
     `𝒪(-dⱼ)` with `dⱼ ≥ 0`, and `K'` is coherent (`isCoherent_X₁`).
   - For `k ≥ max dⱼ`, step 2 (with `-dⱼ + k ≥ 0`) and step 1 (with the biproduct's
     `∑ⱼ πⱼ ≫ ιⱼ = 𝟙`) give `IsAnalyticCechExact` of `E(k)ᵃⁿ` with parameter `m`.
   - The hypothesis applied to `K'` gives `IsAnalyticCechExact` of `K'(k)ᵃⁿ` with parameter
     `m + 1` for `k` large.
   - Twisting keeps the sequence short exact. `isLocallyCechExact_of_exact`, with steps 3 and
     4, then gives `IsAnalyticCechExact` of `K(k)ᵃⁿ` with parameter `m`. This is the chase through
     `H^{m+1}(E(k)ᵃⁿ) → H^{m+1}(K(k)ᵃⁿ) → H^{m+2}(K'(k)ᵃⁿ)`, done on cochains locally over the base.
7. **Descending induction.** `exists_isAnalyticCechExact` runs the induction from step 5 down
   with step 6. It proves that for every `m` and every coherent `K` the twists `K(k)ᵃⁿ` with `k`
   large satisfy `IsAnalyticCechExact` with parameter `m`.
8. **Conclusion.** Let `p : G ⟶ F` be an epimorphism of coherent modules on `ℙⁿ_Y`, and `K`
   its kernel, coherent by `AlgebraicGeometry.isCoherent_kernel`.
   - Step 7 with parameter `0` gives `k₀` such that, for `k ≥ k₀`, `K(k)ᵃⁿ` is locally Čech exact
     in Čech degree `1`.
   - For such `k`, `isLocallySurjective_of_isLocallyCechExact` applies to
     `0 ⟶ K(k) ⟶ G(k) ⟶ F(k) ⟶ 0`, with the sheaf conditions of `G(k)ᵃⁿ` and `F(k)ᵃⁿ`, the
     covering `iSup_complexProjectiveSpaceStandardOpen` and steps 3 and 4. A section of `F(k)ᵃⁿ`
     over `(πᵃⁿ)⁻¹(V)` gives a `0`-cocycle. Locally it lifts to a `0`-cochain of `G(k)ᵃⁿ`, whose
     coboundary comes from a Čech `1`-cocycle of `K(k)ᵃⁿ`. Exactness in Čech degree `1` makes that
     cocycle locally a coboundary `δ a`. Subtracting the image of `a` corrects the lifted
     `0`-cochain to a cocycle, which glues to a section of `G(k)ᵃⁿ`. Hence the direct image of
     `p(k)ᵃⁿ` along `ℙⁿ_Y(ℂ) ⟶ Yᵃⁿ` is locally surjective.
   - `Stacks.SheafOfModules.EpiMono.epi_of_isLocallySurjective` turns this into an
     epimorphism of sheaves of modules on `Yᵃⁿ`, which is the claim.

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

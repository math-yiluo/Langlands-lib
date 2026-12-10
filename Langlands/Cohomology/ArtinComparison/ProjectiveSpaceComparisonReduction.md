# Reduction of degree-zero relative GAGA on projective space to analytic inputs

This module proves `projectiveSpaceModuleDirectImageComparison_of_reductions`: the statement
`ProjectiveSpaceModuleDirectImageComparisonStatement` follows from five statements.

- (I) `ProjectiveSpaceTwistComparisonStatement`: over an affine base the comparison is
  invertible at the nonnegative twists `𝒪(d)`.
- (II) `ComplexModuleAnalytificationPreservesMonoStatement`: analytification of modules on a
  reduced complex scheme locally of finite type preserves monomorphisms.
- (III) `ProjectiveSpaceAnalyticTwistEpiStatement`: over an affine base, the analytic direct
  image of a high twist of an epimorphism of coherent modules is an epimorphism.
- (IV) `ProjectiveSpaceTwistEmbeddingStatement`, used in universe `0`: every module `F` on
  `ℙⁿ_S` embeds into a finite direct sum of copies of a twist `F(k)`.
- (L) `ProjectiveSpaceComparisonLocalizationStatement`: the comparison is invertible at `F` if
  it is invertible at the restriction of `F` to `ℙⁿ_U` for every affine open `U ⊆ Y`.

Throughout, `π : ℙⁿ_Y ⟶ Y` is `complexProjectiveSpaceProjection n Y`, `Φ(F) = (π_* F)ᵃⁿ`,
`Ψ(F) = πᵃⁿ_* (Fᵃⁿ)`, and `c : Φ ⟶ Ψ` is `complexModuleDirectImageComparison` of `π`.
`F(k)` is `(twistFunctor (projectiveSpaceTwistingSheaf n Y.left) k).obj F`. The route is
Serre's argument for projective space in GAGA, n° 13, carried out with sheaves on `Y(ℂ)` in
degree zero.

## Category-theoretic lemmas

The section `NatTrans` proves facts about a natural transformation `c : Φ ⟶ Ψ`.

- `NatTrans.isIso_app_of_iso`, `NatTrans.mono_app_of_iso` and `NatTrans.epi_app_of_iso`
  transport invertibility, injectivity and surjectivity of a component along an isomorphism
  of objects.
- `NatTrans.isIso_app_of_isBilimit`: for additive `Φ` and `Ψ`, `c` is invertible at the point of
  a finite bilimit bicone when it is invertible at every summand. The inverse is
  `∑ᵢ Ψ(πᵢ) ≫ c⁻¹ ≫ Φ(ιᵢ)`. `NatTrans.isIso_app_obj_of_isBilimit` is the same after applying an
  additive functor `G`; it takes the additivity facts as explicit hypotheses, so that they can
  be given across the definitional equality between `X.Modules` and
  `SheafOfModules X.ringCatSheaf`, on which `twistFunctor` is defined.
- `NatTrans.epi_app_of_epi_map` and `NatTrans.mono_app_of_mono_map`: surjectivity of `c` passes
  to the target of `g` when `Ψ(g)` is an epimorphism, and injectivity passes to the source of
  `ι` when `Φ(ι)` is a monomorphism.
- `NatTrans.mono_app_X₃` and `NatTrans.epi_app_X₁` are the two four lemmas, from Mathlib's
  `ShortComplex.mono_of_epi_of_epi_of_mono` and `ShortComplex.epi_of_mono_of_epi_of_mono`
  applied to `S.mapNatTrans c`.
- `preservesFiniteLimits_of_isLeftAdjoint_of_preservesMonomorphisms`: an additive left adjoint
  between abelian categories that preserves monomorphisms is exact. Together with (II) this
  gives `preservesFiniteLimits_complexModuleAnalytification`.

The instances at the start record that `complexModulePushforward` is a right adjoint, so it is
additive. That analytification is a left adjoint and additive are the instances
`isLeftAdjoint_complexModuleAnalytification` and `additive_complexModuleAnalytification` of the
module `Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpiReduction`.

## The affine case

Assume `Y` affine, reduced and locally of finite type. The scheme `ℙⁿ_Y` is then reduced
(`isReduced_complexProjectiveSpace`, from smoothness over `Y`), locally of finite type over
`ℂ` (`locallyOfFiniteType_complexProjectiveSpace`) and locally Noetherian
(`isLocallyNoetherian_complexProjectiveSpace`); these three theorems of the module
`Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwistEpiReduction` serve as local
instances here. Its twisting sheaf is ample (`isAmple_complexProjectiveSpace`,
from `Stacks.ProjectiveSpace.isAmple_projectiveSpaceTwistingSheaf`).

1. **Sums of twists.** `isIso_app_twist_tensorPowModule` shows that `c` is invertible at
   `𝒪(-d)(k)` for `d ≤ k`. That module is isomorphic to `𝒪(k - d)` by `tensorPowModuleAddIso`,
   and (I) applies. `isIso_app_twist_bicone` extends this to a finite direct sum of modules
   `𝒪(-dⱼ)` with every `dⱼ ≤ k`, since the twist is additive.
2. **Dévissage.** `exists_shortExact_bicone` writes a coherent `F` as the end of a short exact
   sequence `0 ⟶ K ⟶ E ⟶ F ⟶ 0` with `K` coherent and `E` isomorphic to a finite direct sum
   of modules `𝒪(-dⱼ)`. The sequence comes from
   `Stacks.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple`; coherence comes from
   `isCoherent_bicone`, `isCoherent_tensorPowModule` and `isCoherent_X₁`.
3. **Surjectivity at high twists** (`exists_epi_app_twist`). For `k` at least every `dⱼ`, `c`
   is invertible at `E(k)` by step 1. By (III), `Ψ` maps `E(k) ⟶ F(k)` to an epimorphism
   for all large `k`. `NatTrans.epi_app_of_epi_map` gives surjectivity of `c` at `F(k)`.
4. **Injectivity at high twists** (`exists_mono_app_twist`). Twisting the sequence of step 2
   by `k` keeps it short exact (`Stacks.AmpleCohomologicalCriterion.shortExact_map_tensorRight`).
   Relative Serre vanishing
   (`Stacks.AlgebraicGeometry.AmpleTwistAcyclicity.exists_isZero_rightDerivedPlus_pushforward_tensorPowModule`,
   with `π` proper and `𝒪(1)` relatively ample by
   `Stacks.RelativeAmpleAffineBase.isRelativelyAmple_iff_isAmple`) gives `R¹π_* (K(k)) = 0`
   for large `k`. Then `π_* E(k) ⟶ π_* F(k)` is an epimorphism (`Functor.epi_map_g`), and so
   is its analytification. The row of `Ψ` is exact because `Ψ` preserves finite limits:
   analytification does by (II), and the analytic direct image is a right adjoint. Step 3
   applied to `K` gives surjectivity of `c` at `K(k)`, and `c` is invertible at `E(k)`. The
   four lemma `NatTrans.mono_app_X₃` gives injectivity at `F(k)`.
5. **Embedding** (`exists_mono_isIso_bicone`). By steps 3 and 4, `c` is invertible at `F(k)`
   for some `k ≥ 0`, hence at a finite direct sum `F(k)^N`. By (IV) there is a monomorphism
   `ι : F ⟶ F(k)^N`, and `F(k)^N` is coherent by
   `AlgebraicGeometry.SheafOfModules.isCoherent_tensorSheaf_of_isInvertible` and
   `isCoherent_bicone`.
6. **Injectivity** (`mono_app_of_isCoherent`). `Φ(ι)` is a monomorphism, since the direct image
   is a right adjoint and analytification preserves monomorphisms by (II).
   `NatTrans.mono_app_of_mono_map` gives injectivity of `c` at every coherent `F`.
7. **Invertibility** (`isIso_app_of_isCoherent_of_isAffine`). Apply the four lemma
   `NatTrans.epi_app_X₁` to `0 ⟶ F ⟶ F(k)^N ⟶ Q ⟶ 0`, where `Q` is the cokernel of `ι`. The row
   of `Φ` is exact because `Φ` preserves finite limits, and `Ψ(ι)` is a monomorphism. `c` is
   invertible at `F(k)^N`, and injective at `Q` by step 6, as `Q` is coherent
   (`AlgebraicGeometry.CoherentAbelian.isCoherent_cokernel`). So `c` is surjective at `F`,
   and with step 6 it is invertible, the target category being abelian.

## The general case

`projectiveSpaceModuleDirectImageComparison_of_reductions` applies (L). For an affine open
`U ⊆ Y`, the complex scheme `Over.mk (U.ι ≫ Y.hom)` is affine, reduced and locally of finite
type. The restriction of `F` to `ℙⁿ_U`, its pullback along `projectiveSpaceOverMap n U.ι`, is
coherent by `isCoherent_pullback`. Step 7 then applies over `U`.

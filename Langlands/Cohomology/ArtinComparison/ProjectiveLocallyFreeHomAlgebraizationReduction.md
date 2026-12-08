# Algebraization of vector bundle morphisms on reduced projective complex schemes

This module proves that the morphism half of projective GAGA for vector bundles,
`ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement` (module
`Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraization`), follows from the
degree-zero comparison of direct images along projective morphisms,
`ProjectiveModuleDirectImageComparisonStatement` (module
`Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparison`).

## Statement

```lean
def ProjectiveAnalyticLocallyFreeHomAlgebraizationReductionStatement : Prop :=
  ProjectiveModuleDirectImageComparisonStatement →
    ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement
```

The premise says: for a projective morphism `f : X ⟶ Y` of reduced complex schemes locally of
finite type and a coherent `𝒪_X`-module `F`, the comparison morphism
`(f_* F)^h ⟶ f^h_* (F^h)` is an isomorphism. The conclusion says: for a scheme `R` over
`Spec ℂ` that is reduced (`IsReduced R.left`) and whose structure morphism is H-projective
(`IsProjectiveMorphism R.hom`), and finite locally free `𝒪_R`-modules `E`, `E'`, every
morphism `ψ : E^h ⟶ E'^h` between their analytifications is
`(complexModuleAnalytification R).map φ` for some `φ : E ⟶ E'`.

`projectiveAnalyticLocallyFreeHomAlgebraizationReduction` proves the statement as the
composite of three implications:

1. `projectiveCoherentGlobalSections_of_directImageComparison` (module
   `Langlands.Cohomology.ArtinComparison.ProjectiveCoherentGlobalSections`): the direct-image
   comparison implies `ProjectiveCoherentGlobalSectionsStatement`, bijectivity of
   `Γ(R, G) → Γ(R^h, G^h)` for coherent `G`;
2. `projectiveAlgebraicCocycleSections_of_globalSections` (module
   `Langlands.Cohomology.ArtinComparison.ProjectiveCocycleSections`): that implies
   `ProjectiveAlgebraicCocycleSectionsStatement`, algebraicity of holomorphic sections of
   vector bundles given by regular matrix cocycles;
3. `projectiveAnalyticLocallyFreeHomAlgebraization_of_cocycleSections` (this module): that
   implies the conclusion.

The module does not prove `ProjectiveModuleDirectImageComparisonStatement`, so it does not by
itself prove `ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement`.

## Injectivity of analytification on reduced schemes

`complexAnalytification_injective_of_isReduced`: if `R.left` is reduced and `R.hom` is locally
of finite type, then for every open `U` the analytification map
`complexAnalytification R U` is injective. Proof: suppose a regular function `a` on `U` has
analytification `0` and `a ≠ 0`. As `R.left` is reduced, `a` is not nilpotent, so its basic
open is nonempty (`basicOpen_eq_bot_iff`). `R.left` is a Jacobson space
(`LocallyOfFiniteType.jacobsonSpace`), so the nonempty locally closed set `basicOpen a`
contains a closed point `x` (`nonempty_inter_closedPoints`). A closed point of a scheme locally
of finite type over the algebraically closed field `ℂ` is the image of a `ℂ`-point
(`pointOfClosedPoint`). At that complex point the value of `a` is nonzero, because the point
lies in `basicOpen a` (`mem_basicOpen_iff_localValue_ne_zero`), contradicting that the
analytification of `a` vanishes.

## The namespace `HomAlgebraization`

Most of these declarations repeat, as public declarations, private auxiliary declarations of
`Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationReduction`. The regular cocycle uses the coordinate matrix `Langlands.Cohomology.ArtinComparison.regularHomFrameChange` and the public frame-change laws in `LocalFrame`. The injectivity step
`unit_injective_of_frame` assumes reducedness and local finite type in place of smoothness.
The frame API these declarations use is `Langlands.Cohomology.ArtinComparison.LocalFrame` (module
`Langlands.Cohomology.ArtinComparison.AnalyticFrameCoordinates`).

Fix frames `b a` of `E` and `c a` of `E'` on opens `U a`, indexed by finite types `I a` and
`J a`.

- `regularHomFrameChange b c a d`: on an open `W` inside `U a` and `U d`, the matrix
  `(frameChange (b d) (b a))ᵀ ⊗ₖ frameChange (c a) (c d)`. Acting on the column-stacked
  (`Matrix.vec`) matrices of morphisms, indexed by `I × J`, it changes the source and target
  coordinates of a morphism matrix from chart `d` to chart `a`. It commutes with restriction
  (`homChange_restrict`), and `regularHomCocycle` shows that these matrices form a regular
  matrix cocycle (`LocalFrame.frameChange_self`, `LocalFrame.frameChange_mul`,
  `Matrix.mul_kronecker_mul`).
- `analyticHomMatrix b c ψ a h`: the matrix of `ψ` over an open `W` of complex points inside the
  complex points of `U a`, in the analytic frames `analyticFrame (b a)` and
  `analyticFrame (c a)`. It commutes with restriction (`analyticHomMatrix_restrict`).
- `holomorphicHomCocycle`: the column-stacked matrices `(analyticHomMatrix b c ψ a le_rfl).vec`
  form a holomorphic cocycle section for the cocycle `regularHomFrameChange`. On overlaps the
  analytic frame changes are the analytifications of the regular ones
  (`LocalFrame.frameChange_analytic`), the two matrices of `ψ` are related by change of basis
  (`basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix`), and
  `Matrix.kronecker_mulVec_vec` rewrites this relation with the Kronecker product.
- `CommonTrivializingOpen E E' W`: both `E` and `E'` are free of finite rank on `W`.
  `commonTrivializingOpen_basis`: if `E` and `E'` are finite locally free, these opens form a
  basis of the topology: intersect a given open with trivializing neighbourhoods of a point for
  `E` and for `E'` and restrict both frames (`restrictFreeIso`).
- `unit_injective_of_frame`: on an open `U` where `E` has a frame, the unit of the
  analytification adjunction at `E` is injective on sections over `U`, for `R.left` reduced
  and `R.hom` locally of finite type: the unit analytifies coordinates
  (`LocalFrame.unit_frameBasis_repr`), and analytification is injective
  (`complexAnalytification_injective_of_isReduced`).
- `algebraicHomMap b c w`: the linear map `Γ(E, U) → Γ(E', U)` with matrix `w` in the frames
  `b`, `c` (`Matrix.toLin`). `unit_algebraicHomMap`: if the analytifications of the entries of
  `w` are the entries of the matrix of `ψ` in the analytic frames, then composing this map with
  the unit at `E'` gives the adjoint transpose `(adjunction.homEquiv _ _ ψ)` of `ψ` on `U`;
  both sides are compared on the basis `frameBasis b` and then coefficientwise in the analytic
  frame of `c`.

## Proof of `projectiveAnalyticLocallyFreeHomAlgebraization_of_cocycleSections`

Assume `ProjectiveAlgebraicCocycleSectionsStatement`, and let `E`, `E'`, `ψ` be as in the
conclusion.

1. Index the cover by all common trivializing opens `U a`; they cover `R.left` by
   `commonTrivializingOpen_basis`. Choose frames `b a` of `E` and `c a` of `E'` on each.
2. The cocycle `g := regularHomFrameChange b c` is regular (`regularHomCocycle`) and the
   column-stacked analytic matrices `v a` of `ψ` form a holomorphic cocycle section for it
   (`holomorphicHomCocycle`). The hypothesis gives regular functions `w a` on `U a` whose
   analytifications are the entries of `v a`.
3. On each `U a`, `θ a := algebraicHomMap (b a) (c a) (w a)` satisfies
   `unit_{E'} ∘ θ a = ψ'` on sections over `U a`, where `ψ'` is the adjoint transpose of `ψ`
   (`unit_algebraicHomMap`).
4. The `θ a` are compatible with restriction between basis opens `W ≤ V`: after applying the
   unit at `E'`, which is injective on `W` (`unit_injective_of_frame`), both sides become `ψ'`
   applied to the restriction, by naturality of the unit and of `ψ'`.
5. `Langlands.Scheme.Modules.BasisHomGluing.exists_hom_of_basis` glues the `θ a` to
   `φ : E ⟶ E'`. The equality `φ ≫ unit_{E'} = ψ'` holds on every basis open, hence everywhere
   (`Langlands.Scheme.Modules.BasisHomGluing.hom_ext_of_basis`). By naturality of the unit,
   `φ ≫ unit_{E'}` is the adjoint transpose of `(complexModuleAnalytification R).map φ`, so
   injectivity of the adjunction bijection gives `(complexModuleAnalytification R).map φ = ψ`.

## Source

Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956), n° 12,
Théorème 2 (printed p. 19, PDF p. 20), proved in n° 14 (printed pp. 22–23, PDF pp. 23–24) by
applying Théorème 1 in degree 0 to the coherent sheaf `Hom(F, G)` (literature ID
`serre-1956-gaga`, SHA-256 `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`).
Here `F` and `G` are finite locally free, the sheaf of homomorphisms is described in local
frames by the cocycle `regularHomFrameChange`, and Théorème 1 in degree 0 is obtained from the
direct-image comparison of SGA 1, Exposé XII, Théorème 4.2, applied to the structure morphism
to `Spec ℂ` (see the module
`Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparison`). The argument in
frames is the same as that of `properAnalyticLocallyFreeHomAlgebraization_of_cocycleSections`
(module `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraizationReduction`).

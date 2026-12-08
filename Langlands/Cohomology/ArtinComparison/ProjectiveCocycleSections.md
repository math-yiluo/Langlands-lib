# Holomorphic sections of algebraic vector bundles on projective complex schemes

## Statement

`ProjectiveAlgebraicCocycleSectionsStatement` is the projective analogue of the Library's
`ProperAlgebraicCocycleSectionsStatement` (module
`Langlands.Cohomology.ArtinComparison.ProperGAGAFrames`), with the smooth proper hypotheses
replaced by `IsReduced R.left` and `IsProjectiveMorphism R.hom`. Let `R` be such a scheme over
`Spec ℂ`, covered by Zariski opens `U a` (`⨆ a, U a = ⊤`, any index type `ι`), and let `g a b`
be matrices of regular functions on `U a ⊓ U b`, indexed by finite types `κ a`, forming a
regular matrix cocycle (`IsRegularMatrixCocycle U g`). Then every family of holomorphic
coordinate vectors `v a` on the complex points of `U a` with `v a = g a b * v b` on the complex
points of `U a ⊓ U b` (`IsHolomorphicCocycleSection R U g v`) consists of analytifications of
regular functions: there are `w a k ∈ Γ(R.left, U a)` with
`complexAnalytification R (U a) (w a k) = v a k`.

In other words, a holomorphic section of the analytification of the algebraic vector bundle
with transition matrices `g` is algebraic. This is the case of vector bundles of the
comparison of global sections in Serre's Théorème 1 (J.-P. Serre, *Géométrie algébrique et
géométrie analytique*, Ann. Inst. Fourier 6 (1956), n° 12, `q = 0`, printed p. 19, PDF p. 20;
literature ID `serre-1956-gaga`, SHA-256
`9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`).

## Auxiliary declarations

- `MatrixCocycle.anFrame g hg a`: the frame of the analytification of `MatrixCocycle.sheaf g`
  on the complex points of `U a`, the analytification (`LocalFrame.analyticFrame`) of
  `MatrixCocycle.frame g hg a` (module
  `Langlands.Cohomology.ArtinComparison.MatrixCocycleModules`).
- `MatrixCocycle.anFrameChange`: over the complex points of an open `V` inside `U a` and `U b`,
  the matrix `LocalFrame.frameChange (anFrame g hg a) (anFrame g hg b)`, whose columns are the
  coordinates in the frame of chart `a` of the sections of the frame of chart `b`, is the
  entrywise analytification of `g a b` restricted to `V` (`LocalFrame.frameChange_analytic` and
  `MatrixCocycle.frameChange_frame`).
- `basis_repr_equivFun_symm_apply`: for a basis `e` of a finite free module, the coordinates of
  the vector `e.equivFun.symm x` are `x`.

## Proof of `projectiveAlgebraicCocycleSections_of_globalSections`

The theorem proves `ProjectiveCoherentGlobalSectionsStatement →
ProjectiveAlgebraicCocycleSectionsStatement`; the premise is the comparison of global sections
of coherent sheaves (module
`Langlands.Cohomology.ArtinComparison.ProjectiveCoherentGlobalSections`).

1. `R.hom` is proper (`isProper_of_isProjectiveMorphism`), so `R.left` is locally Noetherian
   (`LocallyOfFiniteType.isLocallyNoetherian`).
2. `G := MatrixCocycle.sheaf g` is finite locally free
   (`MatrixCocycle.isFiniteLocallyFreeModule_sheaf`), hence of finite presentation, hence
   quasi-coherent and of finite type
   (`Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation`),
   hence coherent on the locally Noetherian scheme `R.left`
   (`Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isQuasicoherent_isFiniteType`).
3. On the complex points of `U a`, let `σ a` be the section of the analytification `G^h` with
   coordinate vector `v a` in the frame `anFrame g hg a`. Its restrictions to smaller opens have
   as coordinates the restrictions of `v a` (`LocalFrame.frameBasis_repr_restrict`).
4. The sections `σ a` agree on overlaps: over the complex points of `U a ⊓ U b`, the
   coordinates of `σ b` in the frame of chart `a` are obtained from its coordinates `v b` in the
   frame of chart `b` by multiplication with the frame change, which is the analytification of
   `g a b` (`MatrixCocycle.anFrameChange`, `Module.Basis.toMatrix_mulVec_repr`). By the cocycle
   law for `v` this is `v a`, the coordinates of `σ a`.
5. The complex points of the `U a` cover all complex points, since the `U a` cover `R.left`.
   The sheaf condition of `G^h` (`TopCat.Sheaf.existsUnique_gluing'`) glues the `σ a` to a
   global section `t` of `G^h`.
6. By the premise, applied to the coherent module `G`, the unit of the analytification
   adjunction is surjective on global sections, so `t` is the image of a global section `s` of
   `G`.
7. Put `w a k` = the `k`-th coordinate of the restriction of `s` to `U a` in the frame
   `MatrixCocycle.frame g hg a`. By naturality of the unit, the image of `s|_(U a)` under the
   unit is the restriction of `t`, which is `σ a`. Since the unit transforms coordinates in a
   frame into their analytifications (`LocalFrame.unit_frameBasis_repr`), the analytification
   of `w a k` is the `k`-th coordinate of `σ a`, which is `v a k`.

Serre deduces the comparison for morphisms (Théorème 2) from Théorème 1 applied to a sheaf of
homomorphisms (n° 14, printed pp. 22–23, PDF pp. 23–24). The module
`Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraizationReduction` uses
`ProjectiveAlgebraicCocycleSectionsStatement` for this purpose, with the cocycle describing the
homomorphism bundle in local frames.

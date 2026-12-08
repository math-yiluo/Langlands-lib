# Projective GAGA for vector bundles from Theorem A and algebraicity of morphisms

This module proves that the existence half of projective GAGA for vector bundles,
`ProjectiveAnalyticLocallyFreeAlgebraizationStatement`, follows from two other Library
statements about a scheme `X` over `Spec ℂ` that is reduced and whose structure morphism is
H-projective (`IsReduced X.left`, `IsProjectiveMorphism X.hom`):

- `ProjectiveAnalyticLocallyFreeQuotientStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotient`, an analytic
  "Theorem A"): every finite locally free sheaf of modules `M` over the holomorphic
  functions `complexHolomorphicRings X` on the complex points of `X` admits an
  epimorphism `(complexModuleAnalytification X).obj E ⟶ M` from the analytification of a
  finite locally free `𝒪_X`-module `E`;
- `ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraization`): for finite
  locally free `𝒪_X`-modules `E`, `E'`, every morphism `ψ` between their
  analytifications is the analytification `(complexModuleAnalytification X).map φ` of a
  morphism `φ : E ⟶ E'`.

The conclusion `ProjectiveAnalyticLocallyFreeAlgebraizationStatement` (module
`Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeAlgebraization`) says: every finite
locally free sheaf of modules `M` over `complexHolomorphicRings X` is isomorphic to the
analytification of a coherent `𝒪_X`-module `F` (`F.IsCoherent`).

The module states the implication as the proposition

```lean
def ProjectiveAnalyticLocallyFreeAlgebraizationReductionStatement : Prop :=
  ProjectiveAnalyticLocallyFreeQuotientStatement →
    ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement →
      ProjectiveAnalyticLocallyFreeAlgebraizationStatement
```

and proves it as `projectiveAnalyticLocallyFreeAlgebraizationReduction`. The two premises
remain hypotheses: this module does not prove either of them, so it does not by itself
prove `ProjectiveAnalyticLocallyFreeAlgebraizationStatement`.

## Source

The argument is Serre's deduction of GAGA Théorème 3 from Lemme 8 and Théorème 2
(J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6
(1956), literature ID `serre-1956-gaga`, n° 17 "Fin de la démonstration du théorème 3",
printed p. 27): a coherent analytic sheaf `M` is a quotient of an algebraic `L₀^h`, the
kernel `N` is a quotient of an algebraic `L₁^h`, the composite `L₁^h → L₀^h` is algebraic by
Théorème 2, and `M` is the analytification of its cokernel because analytification is exact.
Here Théorème 2 is replaced by `ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement` and
Lemme 8 by `ProjectiveAnalyticLocallyFreeQuotientStatement`, which applies only to finite
locally free modules. Since the kernel `N` need not be shown locally free, the second
application is to `kernel p ⊞ M`, which is finite locally free because an epimorphism of
finite locally free modules splits locally (`IsFiniteLocallyFreeModule.kernel_biprod` in
`Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeKernels`).

The proof is the same as that of `properAnalyticLocallyFreeAlgebraizationReduction` (module
`Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction`), with the
smooth proper hypotheses replaced by reduced H-projective ones, and with coherence of the
cokernel in place of finite presentation.

## Proof of `projectiveAnalyticLocallyFreeAlgebraizationReduction`

Write `an` for `complexModuleAnalytification X`. Let `M` be finite locally free.

1. The quotient statement gives a finite locally free `E` and an epimorphism `p : an E ⟶
   M`.
2. `an E` is finite locally free (`IsFiniteLocallyFreeModule.analytification`, in
   `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraizationReduction`), so
   `kernel p ⊞ M` is finite locally free (`IsFiniteLocallyFreeModule.kernel_biprod`). The
   quotient statement applied to it gives a finite locally free `E'` and an epimorphism
   `q : an E' ⟶ kernel p ⊞ M`.
3. The Hom statement applied to `ψ := (q ≫ biprod.fst) ≫ kernel.ι p : an E' ⟶ an E` gives
   `φ : E' ⟶ E` with `an.map φ = ψ`.
4. `F := cokernel φ` is coherent. It is of finite presentation
   (`IsFiniteLocallyFreeModule.isFinitePresentation_cokernel`), hence quasi-coherent and of
   finite type
   (`Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isFinitePresentation`).
   `X.left` is locally Noetherian, because `X.hom` is locally of finite type
   (`isProper_of_isProjectiveMorphism`) over the Noetherian scheme `Spec ℂ`
   (`LocallyOfFiniteType.isLocallyNoetherian`). On a locally Noetherian scheme a
   quasi-coherent module of finite type is coherent
   (`Stacks.AlgebraicGeometry.CoherentKernel.isCoherent_of_isQuasicoherent_isFiniteType`,
   [Stacks, Tag 01XZ]).
5. The isomorphism `an F ≅ M` is the composite of
   - `PreservesCokernel.iso`: `an (cokernel φ) ≅ cokernel (an.map φ)`, since `an`
     preserves colimits (instance `complexModuleAnalytification_preservesColimits`);
   - `cokernelIsoOfEq`: `cokernel (an.map φ) ≅ cokernel ψ`;
   - `cokernelEpiComp`: `cokernel ψ ≅ cokernel (kernel.ι p)`, since `q ≫ biprod.fst` is an
     epimorphism (both factors are);
   - `cokernel (kernel.ι p) ≅ M`: in the abelian category of sheaves of modules, the
     epimorphism `p` is a cokernel of its kernel (`Abelian.epiIsCokernelOfKernel`), and
     cokernels are unique up to isomorphism (`IsColimit.coconePointUniqueUpToIso`).

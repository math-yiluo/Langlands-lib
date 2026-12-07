# Proper GAGA for vector bundles from Theorem A and algebraicity of morphisms

This module proves that the essential surjectivity half of proper GAGA for vector bundles,
`ProperAnalyticLocallyFreeAlgebraizationStatement`, follows from two other Library
statements about a scheme `R` over `Spec ℂ` whose structure morphism is smooth and proper:

- `ProperAnalyticLocallyFreeQuotientStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeQuotient`, an analytic
  "Theorem A"): every finite locally free sheaf of modules `M` over the holomorphic
  functions `complexHolomorphicRings R` on the complex points of `R` admits an
  epimorphism `(complexModuleAnalytification R).obj E ⟶ M` from the analytification of a
  finite locally free `𝒪_R`-module `E`;
- `ProperAnalyticLocallyFreeHomAlgebraizationStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraization`): for finite
  locally free `𝒪_R`-modules `E`, `E'`, every morphism `ψ` between their
  analytifications is the analytification `(complexModuleAnalytification R).map φ` of a
  morphism `φ : E ⟶ E'`.

The conclusion `ProperAnalyticLocallyFreeAlgebraizationStatement` (module
`Langlands.Cohomology.ArtinComparison.ProperLocallyFreeAlgebraization`) says: every finite
locally free sheaf of modules `M` over `complexHolomorphicRings R` is isomorphic to the
analytification of an `𝒪_R`-module `F` satisfying `SheafOfModules.IsFinitePresentation`.

The module states the implication as the proposition

```lean
def ProperAnalyticLocallyFreeAlgebraizationReductionStatement : Prop :=
  ProperAnalyticLocallyFreeQuotientStatement →
    ProperAnalyticLocallyFreeHomAlgebraizationStatement →
      ProperAnalyticLocallyFreeAlgebraizationStatement
```

and proves it as `properAnalyticLocallyFreeAlgebraizationReduction`. The two premises
remain hypotheses: this module does not prove either of them, so it does not by itself
prove `ProperAnalyticLocallyFreeAlgebraizationStatement`.

## Source

The argument is Serre's deduction of GAGA Théorème 3 from Lemme 8 and Théorème 2
(J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6
(1956), n. 17 "Fin de la démonstration du théorème 3", printed p. 27): a coherent analytic
sheaf `M` is a quotient of an algebraic `L₀^an`, the kernel `N` is a quotient of an
algebraic `L₁^an`, the composite `L₁^an → L₀^an` is algebraic by Théorème 2, and `M` is the
analytification of its cokernel because analytification is exact. Here Serre's Théorème 2
is replaced by `ProperAnalyticLocallyFreeHomAlgebraizationStatement` and Lemme 8 by
`ProperAnalyticLocallyFreeQuotientStatement`, which applies only to finite locally free
modules. Since the kernel `N` need not be shown locally free, the second application is
to `kernel p ⊞ M`, which is finite locally free because an epimorphism of finite locally
free modules splits locally (`IsFiniteLocallyFreeModule.kernel_biprod` in
`Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeKernels`).

## Auxiliary results

- `IsFiniteLocallyFreeModule.analytification hE`: the analytification of a finite locally
  free `𝒪_R`-module is finite locally free. Proof: at a complex point `x`, take a
  trivialization `b : free (Fin d) ≅ E.over U` near the image `complexPointToScheme R x`;
  `pullbackFreeOverIso` (from `Langlands.Cohomology.ArtinComparison.AnalyticFrameTransport`)
  turns it into a trivialization of the analytification on the preimage of `U`.
- Instance `complexModuleAnalytification_preservesColimits`: analytification preserves
  colimits, because `complexModuleAnalytification R` is `SheafOfModules.pullback` along
  `complexAnalytificationRingMap R`, the left adjoint in `pullbackPushforwardAdjunction`.

## Proof of `properAnalyticLocallyFreeAlgebraizationReduction`

Write `an` for `complexModuleAnalytification R`. Let `M` be finite locally free.

1. The quotient statement gives a finite locally free `E` and an epimorphism `p : an E ⟶
   M`.
2. `an E` is finite locally free (`IsFiniteLocallyFreeModule.analytification`), so
   `kernel p ⊞ M` is finite locally free (`IsFiniteLocallyFreeModule.kernel_biprod`). The
   quotient statement applied to it gives a finite locally free `E'` and an epimorphism
   `q : an E' ⟶ kernel p ⊞ M`.
3. The Hom statement applied to `ψ := (q ≫ biprod.fst) ≫ kernel.ι p : an E' ⟶ an E` gives
   `φ : E' ⟶ E` with `an.map φ = ψ`.
4. `F := cokernel φ` is of finite presentation
   (`IsFiniteLocallyFreeModule.isFinitePresentation_cokernel`).
5. The isomorphism `an F ≅ M` is the composite of
   - `PreservesCokernel.iso`: `an (cokernel φ) ≅ cokernel (an.map φ)`, since `an`
     preserves colimits;
   - `cokernelIsoOfEq`: `cokernel (an.map φ) ≅ cokernel ψ`;
   - `cokernelEpiComp`: `cokernel ψ ≅ cokernel (kernel.ι p)`, since `q ≫ biprod.fst` is an
     epimorphism (both factors are);
   - `cokernel (kernel.ι p) ≅ M`: in the abelian category of sheaves of modules, the
     epimorphism `p` is a cokernel of its kernel (`Abelian.epiIsCokernelOfKernel`), and
     cokernels are unique up to isomorphism (`IsColimit.coconePointUniqueUpToIso`).

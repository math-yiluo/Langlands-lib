# Morphisms between analytified vector bundles on projective complex schemes are algebraic

Module `Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeHomAlgebraization`, namespace
`Langlands.Cohomology.ArtinComparison`. The module states the proposition
`ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement` and does not prove it. It imports
`Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules` and
`StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective`.

## Statement

Let `X` be a scheme over `Spec ℂ`, written as an object of `Over (Spec (.of ℂ))`, such that
`X.left` is reduced (`IsReduced X.left`) and the structure morphism is H-projective
(`IsProjectiveMorphism X.hom`). Let `E` and `E'` be finite locally free sheaves of modules on
`X.left` (`IsFiniteLocallyFreeModule E`, `IsFiniteLocallyFreeModule E'`). Then every morphism

`ψ : (complexModuleAnalytification X).obj E ⟶ (complexModuleAnalytification X).obj E'`

of sheaves of modules over `complexHolomorphicRings X` is of the form
`(complexModuleAnalytification X).map φ` for some morphism `φ : E ⟶ E'` of sheaves of modules
on `X.left`.

```lean
def ProjectiveAnalyticLocallyFreeHomAlgebraizationStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left], IsProjectiveMorphism X.hom →
    ∀ (E E' : X.left.Modules), IsFiniteLocallyFreeModule E → IsFiniteLocallyFreeModule E' →
      ∀ ψ : (complexModuleAnalytification X).obj E ⟶ (complexModuleAnalytification X).obj E',
        ∃ φ : E ⟶ E', (complexModuleAnalytification X).map φ = ψ
```

In the language of complex geometry: every holomorphic bundle map between the holomorphic vector
bundles underlying two algebraic vector bundles on `X` is algebraic. The proposition asserts
fullness of analytification on finite locally free modules; it says nothing about faithfulness.
It is the projective analogue of `ProperAnalyticLocallyFreeHomAlgebraizationStatement` (module
`Langlands.Cohomology.ArtinComparison.ProperLocallyFreeHomAlgebraization`), which assumes `X`
smooth and proper instead.

## Relation to the source

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956);
literature ID `serre-1956-gaga`. Printed page `p` is PDF page `p + 1`.

- n° 12, Théorème 2 (printed p. 19): for coherent algebraic sheaves `F`, `G` on a projective
  variety `X`, the map `Hom(F, G) ⟶ Hom(F^h, G^h)` is bijective. The proof (n° 14, printed
  pp. 22–23) applies Théorème 1, the comparison `H^q(X, A) ≅ H^q(X^h, A^h)`, in degree `0` to the
  coherent sheaf `A = Hom(F, G)`, using `Hom(F, G)^h = Hom(F^h, G^h)`.

The proposition is the surjectivity half of Théorème 2 for `F = E` and `G = E'` finite locally
free. Serre's "variété" is reduced; the hypothesis `IsReduced X.left` keeps that setting.

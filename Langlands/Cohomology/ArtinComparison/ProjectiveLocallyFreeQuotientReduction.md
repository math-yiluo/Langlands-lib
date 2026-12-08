# Holomorphic vector bundles on projective schemes from Theorem A on projective space

Module `Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotientReduction`, namespace
`Langlands.Cohomology.ArtinComparison`. It imports
`Langlands.AlgebraicGeometry.PointTopology.SchemeClosedPointProofs`,
`Langlands.Cohomology.ArtinComparison.LocallyFreeUnderPullback`,
`Langlands.Cohomology.ArtinComparison.ProjectiveClosedSubschemeDirectImageCoherent` and
`Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotient`.

The module proves that `ProjectiveAnalyticLocallyFreeQuotientStatement` (module
`Langlands.Cohomology.ArtinComparison.ProjectiveLocallyFreeQuotient`: on a reduced H-projective
scheme `X` over `Spec ℂ`, every finite locally free module over the holomorphic functions on
`X(ℂ)` is a quotient of the analytification of a finite locally free algebraic module) follows
from two statements about projective space `ℙⁿ = complexProjectiveSpace n complexBasePoint`:

- `ProjectiveSpaceAnalyticCoherentQuotientStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotient`, Serre's
  analytic Theorem A on `ℙⁿ(ℂ)`): every coherent module `F` over `complexHolomorphicRings ℙⁿ`
  admits an epimorphism `(complexModuleAnalytification ℙⁿ).obj E ⟶ F` with `E` a finite
  locally free module on the scheme `ℙⁿ`;
- `ProjectiveClosedSubschemeDirectImageCoherentStatement` (module
  `Langlands.Cohomology.ArtinComparison.ProjectiveClosedSubschemeDirectImageCoherent`): for a
  closed immersion `i : X ⟶ ℙⁿ` with `X` reduced and a finite locally free module `M` over
  `complexHolomorphicRings X`, the direct image `(complexModulePushforward i).obj M` is
  coherent.

## Statements

```lean
theorem complexModulePullbackPushforward_counit_surjective (f : X ⟶ Y)
    (hf : IsInducing (complexPointMap f)) (M : SheafOfModules.{0} (complexHolomorphicRings X))
    (U : Opens (complexPoints X)) :
    Function.Surjective
      (((complexModulePullbackPushforwardAdjunction f).counit.app M).val.app (op U))

theorem epi_complexModulePullbackPushforward_counit (f : X ⟶ Y)
    (hf : IsInducing (complexPointMap f)) (M : SheafOfModules.{0} (complexHolomorphicRings X)) :
    Epi ((complexModulePullbackPushforwardAdjunction f).counit.app M)

theorem isInducing_complexPointMap_of_isClosedImmersion (f : X ⟶ Y) [IsClosedImmersion f.left] :
    IsInducing (complexPointMap f)

def ProjectiveAnalyticLocallyFreeQuotientReductionStatement : Prop :=
  ProjectiveSpaceAnalyticCoherentQuotientStatement →
    ProjectiveClosedSubschemeDirectImageCoherentStatement →
      ProjectiveAnalyticLocallyFreeQuotientStatement

theorem projectiveAnalyticLocallyFreeQuotientReduction :
    ProjectiveAnalyticLocallyFreeQuotientReductionStatement
```

Here `X Y : Over (Spec (.of ℂ))`, and `complexModulePullbackPushforwardAdjunction f` (module
`Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms`) is the adjunction between the
inverse image `complexModulePullback f` and the direct image `complexModulePushforward f` of
sheaves of holomorphic modules along the continuous map of complex points
`complexPointMap f : X(ℂ) ⟶ Y(ℂ)`.

- `complexModulePullbackPushforward_counit_surjective`: if `complexPointMap f` is inducing, the
  counit `f^* f_* M ⟶ M` is surjective on sections over every open set `U` of `X(ℂ)`.
- `epi_complexModulePullbackPushforward_counit`: under the same hypothesis the counit is an
  epimorphism of sheaves of modules.
- `isInducing_complexPointMap_of_isClosedImmersion`: a closed immersion induces an inducing map
  of complex points.
- `projectiveAnalyticLocallyFreeQuotientReduction` proves the implication
  `ProjectiveAnalyticLocallyFreeQuotientReductionStatement`.

## Source

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956);
literature ID `serre-1956-gaga`. Printed page `p` is PDF page `p + 1`. The reduction is the
argument of n° 15 (printed pp. 23–24), which reduces Théorème 3 for a subvariety `Y` of
`P_r(ℂ)` to the case of `P_r(ℂ)` by extending a coherent analytic sheaf on `Y^h` by zero. It is
applied to the first step of the proof of Théorème 3 on `P_r(ℂ)`: the epimorphism
`𝓗(−n)^p ⟶ 𝓜` from the analytification of `𝒪(−n)^p`, obtained at the opening of n° 17 (printed
p. 27) from n° 16, Lemme 8 (printed p. 24; proof printed pp. 25–27). Serre restricts
the algebraic sheaf obtained on `P_r` to `Y` through the ideal sheaf of `Y`; here the epimorphism
on `ℙⁿ(ℂ)` is pulled back to `X(ℂ)` instead, which needs only that the counit `i^* i_* M ⟶ M` is
an epimorphism.

## Proofs

`complexModulePullbackPushforward_counit_surjective`. Since `complexPointMap f` is inducing,
every open set `U` of `X(ℂ)` is the preimage of an open set `V` of `Y(ℂ)`
(`IsInducing.isOpen_iff`), and after substitution `U` is `(Opens.map (complexPointMap f)).obj V`.
The sections of `f_* M` over `V` are the sections of `M` over `U`. A section `s` of `M` over `U`
is the image under the counit of the image of `s` under the unit at `f_* M`, by the triangle
identity `Adjunction.right_triangle_components` evaluated at `V` and `s`.

`epi_complexModulePullbackPushforward_counit`. The forgetful functor
`SheafOfModules.forget` to presheaves of modules reflects epimorphisms
(`Functor.epi_of_epi_map`), and a morphism of presheaves of modules that is surjective on every
open set is an epimorphism (`PresheafOfModules.epi_of_surjective`); the surjectivity is the
previous lemma.

`isInducing_complexPointMap_of_isClosedImmersion`. The map of complex points is the
post-composition map `p ↦ p ≫ f` on `ℂ`-points with the point topology
`schemePointTopology`, and `isEmbedding_schemeClosedPointMap` (module
`Langlands.AlgebraicGeometry.PointTopology.SchemeClosedPointProofs`) shows that it is an
embedding when `f.left` is a closed immersion.

`projectiveAnalyticLocallyFreeQuotientReduction`. Let `X` be reduced with `X.hom` H-projective
and `M` finite locally free over `complexHolomorphicRings X`. By `IsProjectiveMorphism`, there
are `n` and a closed immersion `i : X.left ⟶ projectiveSpaceOver n (Spec ℂ)` over `Spec ℂ`;
it gives a morphism `j : X ⟶ ℙⁿ` in `Over (Spec (.of ℂ))` (`Over.homMk`). By
`ProjectiveClosedSubschemeDirectImageCoherentStatement` the direct image `j_* M` is coherent,
and `ProjectiveSpaceAnalyticCoherentQuotientStatement` gives a finite locally free `E` on `ℙⁿ`
and an epimorphism `p : E^an ⟶ j_* M`. Then the composite

`(j.left^* E)^an ≅ j^*(E^an) ⟶ j^* j_* M ⟶ M`

of the component at `E` of `complexModulePullbackAnalytificationIso j`, the inverse image
`(complexModulePullback j).map p` and the counit at `M` is the required epimorphism:
`j.left^* E` is finite locally free by `IsFiniteLocallyFreeModule.pullback`, the inverse image
`complexModulePullback j` preserves epimorphisms as a left adjoint
(`Functor.preservesEpimorphisms_of_adjunction`), and the counit is an epimorphism by
`epi_complexModulePullbackPushforward_counit` and `isInducing_complexPointMap_of_isClosedImmersion`.

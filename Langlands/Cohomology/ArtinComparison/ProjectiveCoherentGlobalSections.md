# Global sections of analytified coherent sheaves on projective complex schemes

This module states the comparison of global sections in projective GAGA and derives it from the
comparison of direct images.

## Statement

```lean
def ProjectiveCoherentGlobalSectionsStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [IsReduced X.left], IsProjectiveMorphism X.hom →
    ∀ G : X.left.Modules, G.IsCoherent →
      Function.Bijective (((complexModuleAnalytificationAdjunction X).unit.app G).val.app (op ⊤))
```

For a scheme `X` over `Spec ℂ` that is reduced and whose structure morphism is H-projective,
and a coherent `𝒪_X`-module `G`, the map from the global sections of `G` to the global sections
of its analytification `G^h` on the complex points of `X`, given by the unit of the
analytification adjunction, is bijective.

This is the case `q = 0` of Serre's Théorème 1 (J.-P. Serre, *Géométrie algébrique et géométrie
analytique*, Ann. Inst. Fourier 6 (1956), n° 12, printed p. 19, PDF p. 20; literature ID
`serre-1956-gaga`, SHA-256 `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`):
`Γ(X, G) → Γ(X^h, G^h)` is an isomorphism for every coherent algebraic sheaf `G` on a
projective variety `X`.

## Reduction to the comparison of direct images

`projectiveCoherentGlobalSections_of_directImageComparison` proves
`ProjectiveModuleDirectImageComparisonStatement → ProjectiveCoherentGlobalSectionsStatement`.
The premise (module `Langlands.Cohomology.ArtinComparison.ProjectiveModuleDirectImageComparison`,
SGA 1, Exposé XII, Théorème 4.2 in degree zero) says that for a projective morphism `f : X ⟶ Y`
of reduced complex schemes locally of finite type and a coherent `G`, the comparison
`(complexModuleDirectImageComparison f).app G : (f_* G)^h ⟶ f^h_* (G^h)` is an isomorphism.

Proof. `X.hom` is proper (`isProper_of_isProjectiveMorphism`), hence locally of finite type.
Apply the premise to the structure morphism, as a morphism `f : X ⟶ complexBasePoint` over
`Spec ℂ`; the base point is reduced and locally of finite type over `Spec ℂ` (instances
`isReduced_complexBasePoint`, `locallyOfFiniteType_complexBasePoint`). The
comparison `complexModuleDirectImageComparison f` is defined as the inverse image under
`mateEquiv` of an isomorphism, so its mate is an isomorphism. Mathlib's `unit_mateEquiv`
expresses the composite of the unit of the base point at `f_* G` with the image of the
comparison under the right adjoint as the composite of `f_*` applied to the unit of `X` at `G`
with the mate at `G^h`. The first composite is an isomorphism: the unit at the base point is
an isomorphism (`isIso_complexModuleAnalytificationAdjunction_unit_basePoint`, module
`Langlands.Cohomology.ArtinComparison.ComplexPointAnalytification`), and the comparison is an
isomorphism by the premise. Cancelling the mate shows that `f_*` of the unit of `X` at `G` is
an isomorphism. Its component on the top open of `Spec ℂ` is the unit of `X` at `G` on the
global sections `op ⊤`, which is therefore bijective.

The module does not prove `ProjectiveModuleDirectImageComparisonStatement`.

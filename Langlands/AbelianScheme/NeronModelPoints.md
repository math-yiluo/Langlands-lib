# Integral points of a Néron model are the rational points of its generic fibre

The module `Langlands.AbelianScheme.NeronModelPoints` proves that the integral points
`N(W)` of a Néron model `N : NeronModel W L A` correspond bijectively to the points `A(L)`
of the abelian variety, as groups. It also contains elementary homomorphisms between point
groups.

## Contents

- `GroupScheme.precompPoints a G`: precomposition with a morphism of test objects
  `a : T₁ ⟶ T₂`, a homomorphism `(T₂ ⟶ G.X) →* (T₁ ⟶ G.X)`.
- `GroupScheme.postcompPoints T f`: postcomposition with a homomorphism of group schemes
  `f : G ⟶ H`. `postcompPoints_bijective`: it is bijective when `f` is an isomorphism.
- `NeronModel.genericBase`: the generic point `Spec L ⟶ Spec W`, as a morphism from
  `Over.map ι (Over.mk (𝟙 _))` to the terminal object over `Spec W`.
- `NeronModel.genericPointsHom N : (Over.mk (𝟙 (Spec W)) ⟶ N.group.X) →*
  (Over.mk (𝟙 (Spec L)) ⟶ A.toGrp.X)`. It precomposes with `genericBase`, then passes to
  the base change along `Spec L ⟶ Spec W` (`baseChangePointsEquiv`), then applies the
  inverse of `N.genericIso`.
- `NeronModel.genericPointsHom_bijective` is the Néron mapping property on points.

## Proof

`neron_genericFibreMap_bijective` (module `Langlands.AbelianScheme.NeronModelFromScheme`)
applied to the smooth `W`-scheme `Spec W` says that pullback to the generic fibre is
bijective on morphisms `Spec W ⟶ N`. Precomposition with `genericBase` followed by
`baseChangePointsEquiv.symm` is the adjunction bijection of `Over.mapPullbackAdj`. It equals
this pullback map composed with precomposition by a map between terminal objects of the
slice over `Spec L`. Such a map is an isomorphism. The final step is postcomposition with an
isomorphism.

## Provenance

This is the defining property of Néron models in the form used in the proof of SGA 7 I,
Exposé IX, Proposition 2.2.5 (`Hom_S(S̃, A) = A(K̃)` for the strict localization `S̃`).
Source: transcription `grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`,
proof of Proposition 2.2.5. The generic-fibre comparison uses `Langlands.CommGroupScheme.groupIso` from
`Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction`.

# Shifts of the third vertices of a functorial cone

Module `Langlands.CategoryTheory.FunctorialConeShift`.

## Setting

Let `T : C ⥤ Triangle D` be a functor to the triangles of a pretriangulated category `D` with
distinguished values, together with identifications `e₁ : T ⋙ π₁ ≅ F` and `e₂ : T ⋙ π₂ ≅ G` of
its first two vertices under which its first arrow is `α : F ⟶ G`. The construction
`FunctorialCone.ofTriangleFunctor T e₁ e₂ h hT` (module
`Langlands.CategoryTheory.FunctorialConeOfTriangle`) compares, for every object `X` and every
distinguished triangle `F X ⟶ G X ⟶ Z X ⟶ F X[1]` on `α.app X`, the chosen third vertex `Z X`
with the third vertex of `T X` (`thirdIso`).

## Contents

- `FunctorialCone.shiftTransport T e₁ e₂ h hT hd n ξ : Z P' ⟶ (Z P)[n]` is the map of third
  vertices induced by a morphism of triangles `ξ : T P' ⟶ (T P)[n]`: the third component of `ξ`,
  conjugated by the comparison isomorphisms `thirdIso` at `P'` and at `P` (the latter shifted by
  `n`).
- `FunctorialCone.isIso_shiftTransport`: if `ξ` is an isomorphism, so is the transported map.
- `FunctorialCone.exists_triangleHom_shiftTransport`: if the first two components of `ξ`
  correspond under `e₁` and `e₂` to maps `sF : F P' ⟶ (F P)[n]` and `sG : G P' ⟶ (G P)[n]`, then
  there is a morphism from the triangle of `Z` at `P'` to the shift by `n` of the triangle of `Z`
  at `P` with components `sF`, `sG` and the transported map. It is the composite of the
  comparison isomorphisms of `ofTriangleFunctor`, of `ofTriangleFunctorTriangleIso`, of `ξ`, and
  of the shifts of the inverse comparisons; its components are computed by the component lemmas of
  these isomorphisms.
- `FunctorialCone.shiftTransport_action`: let `ξ : shiftFunctor C n ⋙ T ⟶ T ⋙ Triangle.shiftFunctor D n`
  be natural, let `Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T` be an exchange (functors `Ls` on `D` and `Lg`
  on `C` commuting with the shifts), and let `c : Lg P ⟶ P`, `c' : Lg Q ⟶ Q`, `cs : Q ⟶ P[n]`
  satisfy `c' ≫ cs = Lg(cs) ≫ (shift compatibility of Lg) ≫ c[n]`. Suppose the third components
  satisfy
  `Ls(ξ_P) ≫ (shift compatibility of Ls) ≫ (Ex_P)[n] = Ex_{P[n]} ≫ T(shift compatibility of Lg) ≫ ξ_{Lg P}`
  (hypothesis `hEx`). Then the map `transportMap cs ≫ shiftTransport (ξ.app P)` intertwines the
  action `transportHom` of `(exchangeTriangle … Q c').hom₃` with the shift by `n` of the action
  of `(exchangeTriangle … P c).hom₃` (module `Langlands.CategoryTheory.FunctorialConeExchange`).

## Proof of the action lemma

Both actions are rewritten with `exchangeTriangle_hom₃` as composites of third components of `Ex`
and of `T.map c`. The lemma `shiftTransport_star_chase` proves the identity for the triangles of
`T` from `hEx`, the naturality of `ξ` at `c`, the naturality of `Ex` at `cs`, and the hypothesis on
`c`, `c'` and `cs` (mapped by `T`). The lemma `shiftTransport_chase` then conjugates this identity by
the comparison isomorphisms, using the naturality of the shift compatibility of `Ls`.

## Origin

This is functoriality of the choice of third vertices of distinguished triangles: once the third
vertices are compared with those of a functorial family of triangles, maps between triangles of
the family (here shift isomorphisms and exchanges along pullbacks) transport to the chosen third
vertices, and identities between them transport by conjugation.

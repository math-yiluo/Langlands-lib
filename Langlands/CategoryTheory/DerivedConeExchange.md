# Exchange of derived cone triangles

`Langlands.DerivedCone.derivedConeTriangleExchange` constructs a natural
morphism between two functors to triangles in derived categories. Its
inputs are natural transformations `τ : F ⟶ G` and `τ' : F' ⟶ G'` of
additive functors between abelian categories with derived categories. The
source categories `C` of `τ` and `C'` of `τ'` both admit K-injective
resolutions (`HasKInjectiveResolutions`). The additive comparison functors
`t` on the source categories and `s` on the target categories come with maps

```
a : F ⋙ s ⟶ t ⋙ F'
b : G ⋙ s ⟶ t ⋙ G'
```

with `s(τ) ≫ b = a ≫ τ'(t)`. The functor `t` preserves K-injective
complexes. The functors `Lt` and `Ls` on derived categories come with
isomorphisms `γt` and `γs` to the levelwise functors after localization of
complexes. The functor `Ls` commutes with integer shifts, and `γs.hom`
respects the shift structures on the two composites.

On complexes, `mappingConeTriangleExchange` uses Mathlib's
`CochainComplex.mappingCone.mapTriangleIso` to identify the image of the
cone triangle under `s` with the cone triangle of the image. It then
applies `CochainComplex.mappingCone.triangleMap` to the square given by
`a` and `b`. Naturality of the comparison of mapping cones follows by
checking the two summand inclusions in each degree. The same check gives
its compatibility with composition of additive functors and with natural
transformations between them.

On K-injective complexes, `γs` compares the source triangles by passing
to the induced functors on triangles. The target comparison uses `γt`
and the factorization `derivedConeTriangleFac` at `t I`. The universal
property of localization lifts the exchange from these representatives to
a natural transformation

```
derivedConeTriangle τ ⋙ Ls.mapTriangle ⟶ Lt ⋙ derivedConeTriangle τ'
```

The component lemmas compute the exchange using the localized square on
each representative. The third component comes from the actual
mapping-cone map of that square.

`mappingConeTriangleExchange_comp_hom₃` proves the pasting law on third
vertices. The comparisons `ut : t₃ ⟶ t₂ ⋙ t₁` and `us : s₃ ⟶ s₂ ⋙ s₁`
relate the functors of the third exchange to the composites. The
hypotheses `ha` and `hb` compare its first two maps, after applying `ut`
on the target side, with the pasted maps preceded by `us` on the source
side. The proof uses composition of maps of mapping cones and
compatibility of `mapTriangleIso` on third vertices.

The derived law `derivedConeTriangleExchange_comp_hom₃` has the same
square hypotheses. It additionally requires the derived comparisons
`cLt` and `cLs` to agree on every localized complex with the images of
`ut` and `us` under the factorization isomorphisms. The proof applies
the law on complexes to K-injective representatives and extends the
equality with `natTrans_ext_kInjective`.

The construction combines Mathlib's mapping-cone API with the
localization in `Langlands.CategoryTheory.DerivedConeTriangle`.

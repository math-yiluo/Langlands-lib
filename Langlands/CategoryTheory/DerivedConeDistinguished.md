# The derived cone of a natural transformation on a distinguished triangle

Module `Langlands.CategoryTheory.DerivedConeDistinguished`, namespace `Langlands.DerivedCone`.
Everything in the module is proved.

## Result

Let `C` and `D` be abelian categories with derived categories, `C` with K-injective resolutions,
and let `τ : F ⟶ G` be a natural transformation of additive functors `F G : C ⥤ D`. The module
`Langlands.CategoryTheory.DerivedConeTriangle` constructs the functor
`derivedConeTriangle τ : DerivedCategory C ⥤ Triangle (DerivedCategory D)`. Its value at `X` is
a distinguished triangle `R(F) X ⟶ R(G) X ⟶ H X ⟶ R(F) X[1]` on the morphism `(Rτ)_X`, so its
third vertex `H` is a functorial cone of `Rτ`.

- `exists_distinguished_derivedConeTriangle τ T hT`: if `T` is a distinguished triangle of
  `DerivedCategory C`, then `H T.mor₁` and `H T.mor₂` are the first two morphisms of a
  distinguished triangle of `DerivedCategory D`.

The module does not equip `H` with a commutation with shifts and does not show that `H` is a
triangulated functor. The theorem only says that some third morphism completes
`H T.mor₁, H T.mor₂` to a distinguished triangle. This suffices for long exact cohomology
sequences.

## Proof

1. *Reduction to a mapping cone* (`exists_distinguished_of_iso`). A pair of composable morphisms
   isomorphic, as a diagram, to the first two morphisms of a distinguished triangle is itself the
   first two morphisms of a distinguished triangle. Choose K-injective complexes `I`, `J` with
   `T.obj₁ ≅ Q I` and `T.obj₂ ≅ Q J`. The morphism `T.mor₁` is then the image of a morphism of
   complexes `φ : I ⟶ J` (`CochainComplex.IsKInjective.exists_Q_map_eq`). Mathlib's
   `CochainComplex.IsKInjective.Qh_map_bijective` lifts it to a morphism of the homotopy category,
   since the localization `Qh` is bijective on morphisms into a K-injective complex, and the
   quotient from cochain morphisms to homotopy classes is surjective
   (`HomotopyCategory.quotient`, `Functor.map_surjective`). `Q` itself is not injective on
   cochain morphisms: homotopic morphisms have the same image. The mapping cone of `φ` is
   K-injective (`isKInjective_mappingCone`, module
   `Langlands.CategoryTheory.DerivedConeTriangleQuotient`), and `T` is isomorphic to the image of
   the standard triangle
   `I ⟶ J ⟶ cone(φ) ⟶ I[1]` (Mathlib's `exists_iso_of_arrow_iso`). So it suffices to treat
   `Q φ` and `Q (inr φ)`. On K-injective complexes `H` is the image of the mapping cone of `τ`
   (`derivedConeTriangleFac`). So it suffices to show that the images under `Q` of the induced
   maps `cone(τ_I) ⟶ cone(τ_J) ⟶ cone(τ_{cone φ})` are the first two morphisms of a
   distinguished triangle.
2. *Two total complexes of a square* (`coneSwap`, `coneSwapIso`). A commutative square of
   cochain complexes `φ₁ ≫ β = α ≫ φ₂`, with `φ₁ : K₁ ⟶ L₁`, `φ₂ : K₂ ⟶ L₂`, `α : K₁ ⟶ K₂` and
   `β : L₁ ⟶ L₂`, has two total complexes. One is the mapping cone of the map
   `cone(φ₁) ⟶ cone(φ₂)` induced by `(α, β)`. The other is the mapping cone of the map
   `cone(α) ⟶ cone(β)` induced by `(φ₁, φ₂)`. `coneSwap` is a morphism between them. It is the
   induced map on `cone(φ₂)`. On `cone(φ₁)` it is given by the cochains `-(inl α ∘ inl)` on `K₁`
   and `inl β ∘ inr` on `L₁` (`coneSwap_eq` is the cocycle condition). The `coneSwap` of the
   transposed square is its inverse (`coneSwap_coneSwap`). Under `coneSwap`, the map of mapping
   cones induced by the `inr` of the rows corresponds to the `inr` of the map of the columns
   (`map_inr_coneSwap`).
3. *The mapping cone of `τ` on a mapping cone* (`mappingConeConeIso`). An additive functor
   commutes with mapping cones (Mathlib's `CochainComplex.mappingCone.mapHomologicalComplexIso`).
   Under these isomorphisms `τ_{cone φ}` is the map of mapping cones induced by `τ_I` and `τ_J`
   (`natTrans_app_mappingCone`). With `mapIso` (the isomorphism of mapping cones induced by an
   isomorphism of arrows) and step 2 applied to the square `(F φ, G φ, τ_I, τ_J)`, this gives
   `cone(τ_{cone φ}) ≅ cone(cone(τ_I) ⟶ cone(τ_J))`. It identifies the map induced by `inr φ` with
   the `inr` of the map `cone(τ_I) ⟶ cone(τ_J)`
   (`mappingConeTriangleFunctor_map_inr_comp_mappingConeConeIso`).
4. *Conclusion* (`exists_distinguished_mappingConeTriangleFunctor`). The standard triangle of
   the map `cone(τ_I) ⟶ cone(τ_J)` is distinguished in the derived category (Mathlib's
   `DerivedCategory.mappingCone_triangle_distinguished`). By step 3 its first two morphisms are
   isomorphic to the images of `cone(τ_I) ⟶ cone(τ_J) ⟶ cone(τ_{cone φ})`.

The module also records `exists_distinguished_map`: a triangulated functor sends the first two
morphisms of a distinguished triangle to the first two morphisms of a distinguished triangle.

## Provenance

The isomorphism between the two total complexes of a commutative square of complexes, a sign
change on one summand, is the standard symmetry of the total complex of a double complex in its
two directions. The module applies it to the square formed by `τ` on the two ends of `φ` to
compare the cone of `τ` on a cone with the cone of the induced map of cones. This use is internal
to the Library: it gives long exact cohomology sequences for functorial cones built with
`derivedConeTriangle`.

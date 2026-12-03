# Composition of geometric inverse images on singletons

For composable scheme maps `f : Z ⟶ X` and `g : V ⟶ Z`, `functorComp_hom_app_single` identifies the derived composition comparison on the singleton of an étale module sheaf in any degree `n : ℤ`. After the comparison for `g ≫ f`, its component is the composite of the image of the singleton comparison for `f`, the singleton comparison for `g`, and the singleton image of the ordinary geometric coefficient comparison.

The proof applies `DerivedSingletonComparison.comp_hom_app_single` to the three geometric inverse-image functors, using `inverseImageComp R f g` and the normalization `functorComp_hom_app_Q R f g` on complexes. For `plusFunctorComp_hom_app_single`, the faithful inclusion of the bounded-below derived category sends the preimage isomorphisms to the corresponding components of the unbounded comparisons. The unbounded identity then gives the bounded-below identity.

# Homology of finitely supported families of cochain complexes

For a commutative ring `R` and a type `B`, `functor R B` is the endofunctor of `R`-modules
`M ↦ B →₀ M`, acting by `Finsupp.mapRange`. It preserves exactness of short complexes
(`functor_map_exact`): a finitely supported family in the kernel of the second map is the image
of a finitely supported family, by choosing preimages of the nonzero members. Hence it preserves
homology (`functor_preservesHomology`, through `Functor.preservesHomology_of_map_exact`).

`single R B b` is the natural transformation `M → B →₀ M` placing an element at `b`, and
`singleChain C b` the corresponding cochain map from a complex `C` of modules to the complex of
its finitely supported families. `lsum_homologyMap_bijective` states that the induced maps on
homology assemble to a bijection `(B →₀ Hⁿ(C)) → Hⁿ(B →₀ C)`. By Mathlib's
`ShortComplex.homologyMap_mapNatTrans` each map is the composite of the homology comparison
isomorphisms of the identity functor and of `functor R B` with `single b`, so their sum is the
comparison isomorphism precomposed with `Finsupp.mapRange` of an isomorphism.

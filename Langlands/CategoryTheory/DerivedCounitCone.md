# Functorial cone of a derived counit

Let `L ⊣ R` be an adjunction of additive functors between abelian categories.
Suppose the target category of `L` has K-injective resolutions. Let the lift `L'`
of the termwise functor `L` be left adjoint to `R.rightDerivedFunctor`, with
counit compatible with the original adjunction on the homotopy category.

`Langlands.DerivedCone.counitFunctorialCone` constructs a functorial distinguished
triangle for the derived counit. The ordinary mapping cone triangles on
K-injective complexes descend to the derived category. The comparison
isomorphisms on the first two vertices identify them with
`R.rightDerivedFunctor ⋙ L'` and the identity. The counit comparison identifies
the first arrow of the triangle with the derived counit.

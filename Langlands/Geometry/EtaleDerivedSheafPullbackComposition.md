# Composition on derived sections of étale sheaves

For `f : Z ⟶ X`, `g : V ⟶ Z` and a sheaf `F` of `R`-modules on the small étale site of `X`, `sheafDerivedPullback_comp` identifies successive pullback of its derived global sections with pullback along `g ≫ f`. On the coefficient sheaf the final map is the component of `inverseImageComp R f g`.

Apply `FunctorPullbackComparison.restrictPullback_comp` to the degree-zero singleton functors into the three bounded-below derived categories, using their respective derived global-section functors. The maps of squares are `plusSingleIso`. Their composition law is `plusFunctorComp_hom_app_single`, and the composition law on bounded-below coefficients is `derivedPullback_comp`. Naturality in the general restriction formula gives the stated equality of components.

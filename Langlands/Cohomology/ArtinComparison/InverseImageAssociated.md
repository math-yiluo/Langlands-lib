# Classical inverse image of the associated sheaf of a finite geometric torsor

The inverse image on the classical site preserves finite limits. For a finite
geometric torsor, its product-sheaf morphism is an isomorphism by the stalk
calculation. Thus it preserves the invariant limit defining associated
sheaves. The constant-sheaf comparison identifies the coefficients with the
constant module sheaf on the classical site.

For a diagram of geometric torsors and coefficient actions,
`classicalAssociatedSystem` has at every index the actual associated sheaf
for the analytified torsor. The proof transports the étale transition maps
through the component comparisons. The comparison with a cover transition
intertwines pullback on cover sections. The comparison with a coefficient
transition is naturality in the module action. Together these show that
`classicalAssociatedSystem_map_comparison` characterizes the transported
transition as coefficient reduction followed by the inverse of classical
cover comparison. The resulting isomorphism of diagrams is
`inverseImageAssociatedSystemIso`.

# Evaluation in frames after successive inverse images

An associated sheaf of modules consists of invariant sections on a cover.
A lift from an étale chart into that cover evaluates each invariant
section on the graph of the lift. The theorem
`etaleCrossCoverMap_sectionEvaluation` composes that graph with the
cover map and then applies the coefficient map. Its proof uses the
formula for the invariant inclusion and naturality of the map of
constant sheaves.

`inverseImageAssociatedSectionEvaluation` evaluates after the comparison
to the associated sheaf of the base-changed cover. This evaluation
commutes with coefficient maps. Along an étale morphism it agrees
with evaluation on the projected lift via the restriction comparisons.

For two successive inverse images,
`inverseImageAssociatedSectionEvaluation_comp` allows a change of
cover and coefficients after the first inverse image. The chart lifts
must agree under the canonical iterated pullback comparison and the
base change of the cover map. The proof uses the composition and
cover-change laws for the associated-sheaf comparison and the
section evaluation formula for cross-cover maps.

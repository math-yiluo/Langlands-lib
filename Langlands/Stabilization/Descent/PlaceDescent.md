# Descent inclusions over the completions of a number field

`PlaceDescent` constructs the localizations in `DescentSelectionStatement`
and `DescentCentralLiftStatement` for an inclusion of group schemes over a
number field. The ambient group is smooth and affine. The inclusion is a
monomorphism of the underlying objects over the base. No reductivity
hypothesis is needed for the square.

`completion v` equips the type underlying `Global.placeCompletion F v`
with its field and algebra structures by cases on `Global.Place F`.
`embedding v` uses the standard embedding of the global algebraic closure
in the algebraic closure of that completion. `points` evaluates the
original group scheme on this latter algebra over the number field.
The local Galois group acts by automorphisms of the coefficients.

`globalInclusion` and `localInclusion` use postcomposition on points.
For local constancy of an orbit in `local_orbit`, transport the point
through the base change equivalence to the group over the completion.
Smoothness and affineness are preserved by pullback. Hence
`TwistedElliptic.StableIndexCount.smul_locallyConstant` applies over that
field, and naturality transports the orbit map back.

`restriction` uses the decomposition homomorphism and extension of points
along `embedding v`. Associativity of composition gives `square` for
every group morphism. Passing to cocycles gives `localize_map` on locally
constant first cohomology. On both groups of the inclusion the restrictions
are definitionally the maps of `AdjointLocalization`, as recorded by
`locI_eq` and `locG_eq`. For an adjoint group `neutral_of_places` extracts
the finite and real hypotheses from neutrality at every place and invokes
`AdjointLocalization.adjoint`.

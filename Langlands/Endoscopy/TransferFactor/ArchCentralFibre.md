# Integration spaces for individual local factors

`Fibre V` packages a σ-finite measure space, a complex weight and a map
to the space `V` on which a test is evaluated. Its evaluation on `f`
integrates the product of the weight and the pullback of `f`. The
predicate `Good` requires this product to be integrable. `Fibre.form`
makes evaluation a complex linear form on any submodule for which all
tests are good, by additivity of the integral and scalar multiplication.

This is the single-coordinate part of the internal product description
in `ArchCentralOrbitalPieces`. `Piece.fibre` extracts it from a piece,
with `fibre_eval` identifying its evaluation with `Piece.value`.
`Piece.assemble` combines a family of fibres with a measured tail
space and its weight.

`Fibre.disjoint` takes the disjoint union of a finite family, allowing
the integration spaces to vary. A set is measurable precisely when
its restriction to each component is measurable. Each inclusion is a
measurable embedding because the inverse image of its image on any
other component is empty. The measure is the sum of the pushforwards
along these inclusions. `good_disjoint` pulls integrability back to
each component. Under these integrability hypotheses `eval_disjoint`
computes the integral as the sum of the individual evaluations by the
finite sum formula for measures and change of variables.

`Local.samples_iff_matches` applies `Local.interpolates_iff_matches`
to these integrals on a source and an auxiliary target fibre. For
finite-dimensional real models and integrability on the corresponding
test spaces, simultaneous interpolation is equivalent to equality of
the two integrals on every matching pair. This criterion makes no
regularity assumption on the points in the fibres.

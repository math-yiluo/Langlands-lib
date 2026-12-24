# Hilbert–Schmidt operators from almost-everywhere bounds

`HasCountableAEBounds` asks for a countable family of real functions with
integrable squares. For every input to a continuous linear map from a complex
Hilbert space into $L^2(\mu;\mathbb C)$, one family member must dominate the
norm of the output almost everywhere. Both the member and the exceptional set
may depend on the input. This is a variant of the countable majorant criterion
in `HilbertSchmidtCountableBounds` for applications to outputs with jumps, such
as truncated functions.

For each majorant, the set of inputs it covers is closed by subsequential
almost-everywhere convergence under $L^2$ convergence. Baire's theorem gives
a ball in one such set. Subtracting the image of its center gives a bound by
twice that majorant on a ball about zero (`HasCountableAEBounds.on_ball`).

`HasCountableAEBounds.isHilbertSchmidt` applies this bound to the span of any
finite subset of a Hilbert basis. Expand in a basis of this span to construct
pointwise linear functionals representing the operator there. A countable
dense subset of the ball in the span suffices to bound their operator norms
almost everywhere by the new majorant divided by the radius. Precompose with
orthogonal projection and apply `hilbertSchmidtDominatedEvaluation`. The
resulting integral bound for finite sums of squared image norms is independent
of the subset. This proves summability even when the full domain is
nonseparable.

On a finite measure space, natural number constants give the family for
`isHilbertSchmidt_of_ae_bounded` when each image is essentially bounded.

# Recognizing the alcove fixer on all grades

The module gives the filtration argument in `FacetHeckeFormula`, extending the
residual double class comparison in the proof of Waldspurger 2009, Proposition
4.5. The converse to `Inherited.At.red_mem_borel` follows from rational
lattice detection and a directed index estimate.

Take `g` in the full fixer at `v` whose reduction belongs to the residual
Borel of an incident alcove represented by `p`. For any `y` in this alcove,
all interior points between `v` and `y` are also in it. Indeed, for every
wall, `p` and `y` lie on the same strict side and `v` lies on the corresponding
weak side. This proves `Transport.InClosure.sameAlcove_interior`.

Choose a common denominator for the coordinate valuations. Applying
`NoCrossing.segment_induction` to the segment from `v` to `y` gives a first
step ending at `y` or an interior point `z`. On this step `Gridded.detect`
expresses membership in each lattice at the endpoint as membership in a
lattice at `v` together with a support condition on its grade. This support
condition is exactly a cut in `Transport.filtration`, so the Borel hypothesis
and equivariance of reduction give preservation of the endpoint lattices.
The valuation height vanishes at the starting fixer. Thus `fixesRational`
proves that `g` fixes the endpoint.

When the endpoint is interior, `fixer_relIndex_bound` bounds the index
of the common fixer of `z` and `v` intersected with the fixer of `y`,
inside that common fixer, by the corresponding depth-zero lattice index.
The latter is one because `z` and `y` belong to the same alcove. The fixer
index is finite, so `g` fixes `y`. This proves `Inherited.At.red_mem_borel_iff`.
Triviality on the grades then implies `gradeKernel_le_alcoveFixer`.

For `red_mem_borel_of_sends`, let `m` realize a graded translation and let
`g` lift the motion transporting the same cuts, with the prescribed central
height and the prescribed final root values. Then `m⁻¹ g` belongs to the
point fixer by `coset_iff`. Composing the grade maps of this element with
those of `m` gives the grade maps of a lift, so that comparing the two ways
of transporting a cut shows that `m⁻¹ g` preserves it. The recognition
property then yields `factor_of_sends`, absorbing the discrepancy into
the alcove fixer on the right of `g`.

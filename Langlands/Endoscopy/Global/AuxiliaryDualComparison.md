# Independence of the torus formula up to conjugation

`move_torus` concerns a homomorphism of complex dual groups for a z-extension.
If it agrees with dual pullback on one compatible pair of maximal tori, it
agrees up to a single inner conjugation on any other compatible pair.

The descent argument extends the normalizer argument in `ZDualTori` to two
different tori. Choose a geometric conjugation between the two upstairs tori.
The morphism of each torus to its downstairs counterpart has a geometric
section by `ZDual.geometric_section`. Composing the first section with the
conjugation and the second quotient gives a morphism downstairs. This morphism
is conjugation by the projected point after composing with the torus inclusion.
Reversing the construction supplies its inverse, as one sees by cancellation
against the closed inclusions. The same cancellation proves that the square
of torus maps commutes.

Apply `DualModel.compare` to both conjugations. The commuting square identifies
the two pullbacks of any dual torus point. If the resulting upstairs and
downstairs conjugators are `t` and `y` respectively, the required conjugator
is `i(y)⁻¹ t` for the given dual homomorphism `i`.

# Character heights during a joint perturbation

`Move.SameHeight` means that changing both endpoints preserves evaluation of
their difference on all restricted rational characters of the chart. This is
the position-dependent term of the height equation in `Chart.CarriesTo`.

`SameHeight.transfer` sums the change of displacement over the split Weyl
group. For each root, right multiplication by the reflection in that root
permutes the summands. Since this reflection negates the root, the sum
vanishes on that root. On weights annihilating coroots it multiplies the original
change by the order of the group. The central vanishing criterion
`OriginMove.central_apply_fixed` now applies to the sum. Restricted characters
of the partner chart are fixed for the common transport and annihilate the
coroots, so cancellation of the nonzero order gives the partner equality.

For a move with transporter fixed over the tame field, `height_tame` combines
the valuation of a character of the transporter with the integral height of
the rational element. Thus the original displacement has tame values on the
restricted rational characters.

`representatives` starts with two positions with tame root values and this
last tameness condition on the original displacement. It chooses a tame
representative for the first position. The restricted height theorem corrects
the perturbed displacement by a functional vanishing on roots to restore the
original character values. Applying `facetTameRepresentative` to the corrected
displacement preserves both sets of values. Adding the result to the first
representative gives the second, and both position equations persist because
they depend only on the root values.

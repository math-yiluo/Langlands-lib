# The class of a marking at the residue prime

For a regular rational entry in a division algebra and a triple with matching
norm, `VirtualReference.equivalent_of_matchesAtP` identifies the local classes
of any two rational changes $b,c$ of the reference form matching the same
crystalline entry. `Marking.equivalent_atP` applies this to the coefficient
of the polarization pulled back along a marking, using `MatchesAtP.pullback`.

## Comparison of local pairings

`AtPCoordinates.localPairing` evaluates the crystalline pairing in a given
frame, inserting a coefficient in $\mathbf Q_p\otimes F$ on the reference
polarization. Inserting the frame's own coefficient gives the Hodge form
multiplied by its scale. A product in the coefficient algebra acts by moving
one factor to the first argument in the translated coordinates.

Choose both frames with the same coefficient embedding. By
`AtPCoordinates.transition` they differ by pullback by a local unit $z$.
The adjoint formula `VirtualWitt.local_operator` identifies the first pairing
with the pairing of the second frame for the coefficient $b\bar z z$.
Hence the translated action of $d=b\bar z z/c$ in the first argument of
the Hodge pairing changes its values only by the ratio of the scales.

A nonzero value of the perfect pairing puts this ratio in the unramified
field. Nondegeneracy then makes the whole translated action scalar. Evaluating
at the inverse norm conjugator and using injectivity of the field inclusion
shows that $d$ becomes a scalar after extension. Coefficient Frobenius fixes
$d$, so the scalar lies in $\mathbf Q_p$. Inverting it gives
$c=a b\bar z z$ as proved in `AtPCoordinates.norm_relation`. The field
inclusion carries conjugation to the base-changed involution and its image
commutes with the rational entry, giving `VirtualChange.Equivalent`.

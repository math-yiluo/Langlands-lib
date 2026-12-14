# Right action after transport to the rational entry

`VirtualWitt.returned` precomposes a frame with right multiplication by the inverse of the norm conjugator. In these coordinates the period identity gives the action of the rational generator. Indeed, the transported period operator cancels multiplication by that generator, by `normConjugator_period`.

`returned_right` extends this identity to the field generated over the centre by the rational entry. For the centre itself, right multiplication agrees with left multiplication, and the two actions on the abelian variety agree by hypothesis. Induction on the generated algebra finishes the proof using additivity and multiplicativity of pullback for the commutative field action. Only the period and action equations of the comparison space are needed.

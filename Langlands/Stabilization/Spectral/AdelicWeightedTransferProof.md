# Summing weighted characters over matching source pairs

`adelicWeightedTransfer` proves `AdelicWeightedTransferStatement`. The passage
from individual comparisons to term (2) of Mœglin–Waldspurger, vol. II,
X.5.8, p. 1217, takes place at a fixed target pair and a fixed evaluation.

For one endoscopic datum, `DiscreteSource.weighted_sum` projects the finite
incidence set from `TransferRows.Controls.finite_incidence` onto the set of
source pairs. A nonzero coordinate at an active index of a matching row puts
the pair in this projection. Indeed the label condition relates the source
infinitesimal character to the row destination, and uniqueness of restriction
identifies that destination with the prescribed character. Visibility follows
from the choice of active indices.

Expand `LeviEvaluation.eval` using `eval_apply`. By the assumed comparison,
the restricted value at each source pair equals the finite linear combination
of the matching coordinates, with all coordinates set to zero off the fibre.
Thus its support lies in the same finite projection. For each active coordinate,
finite support implies summability on the product of the two source label sets.
`Summable.tsum_prod` identifies this sum with the ordered sums defining
`transferredPart`. Multiply the resulting `HasSum` statements by the individual
weighted characters and add over the active set.

Finally, membership in the level set of endoscopic data allows the argument
with the enlarged ramification set for each datum. Linearity of `eval` gives
the claimed formula after inserting the global coefficients and summing.

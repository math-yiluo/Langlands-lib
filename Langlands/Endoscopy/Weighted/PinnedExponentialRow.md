# The shifted covering Levi of an exponential row

This module relates the exponential representatives of Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §5.4, to the connected
centralizer and the passage to the simply connected cover in §§4.3–4.4.

`PinnedLevi.ExponentialPosition` takes a shifted exponential row at a
specified surviving twist. It uses the original Levi embedding through the
Levi of the connected centralizer and specifies the position of the
semisimple factor. The position includes the covering square, the subgroup
inclusions for this twist, the centrality of the translation and ordinary
regularity in the connected centralizer.

`incl` identifies the row inclusion on rational points by the Levi
square. For `factor` the equality of the original group coordinates and
the chosen origin turn the row's exponential product into the product in
the original twisted space. The differential of the covering square and
the inverse property of the projection on the stable locus give the
lifting equation in `projection`.

`shifted` constructs `ShiftedLevi` using the row's own refinement and
identity coordinate maps. Equivariance for the covering action is the
restriction law of the row projection. The regularity theorem for shifted
projections gives regularity at every refined point. The geometric
exponential pair and the product just computed give the Jordan
decomposition and the logarithm in the connected centralizer by
`CentralizerLevi.jordan_of_pair` and `CentralizerLevi.log_of_pair`.
This construction takes the geometric position as input.

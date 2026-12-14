# Tensor phase at a Cayley wall

`wallTensorPhase` evaluates the transported difference of the target and seed exponents at a compact logarithm $x$ of the wall point $b$. Both exponents use the inverse Weyl index. This is the phase needed to evaluate `wallShiftFactor` in `HasLimitSplitWallFormula`.

For a finite-dimensional representation equipped with its Harish-Chandra module, `action_wall_of_splitWeight` gives the action of $b$ on every vector transforming under the split exponential chart by a single weight. The hypotheses include membership of $b$ in the maximal compact subgroup and the rank-one wall condition. The logarithm is in the inverse Cayley Cartan.

The argument differentiates the chart action to recover the Lie weight and then transports the vector by the exponential of the represented Cayley generator. The conjugation formula for the exponential, applied in the endomorphism algebra, makes this a Lie algebra intertwiner. The wall point fixes both root vectors used in the generator. Harish-Chandra covariance therefore makes its action commute with the intertwiner. Exponentiating the transported weight at $x$ and cancelling the intertwiner proves the stated action on the original vector.

`wallShiftFactor_eq_phase` applies this result to the basis vector specified by unique weight selection. The coordinate of that vector in its own basis position is one. The identity `wallShiftWeight_eq` then expresses the phase without any basis choice. In particular the value agrees for all logarithms satisfying the hypotheses.

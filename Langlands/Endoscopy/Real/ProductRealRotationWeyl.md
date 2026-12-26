# Signed substitution on the rho cover

For a compact Cartan frame $F$, `RealizesMove n p` means that inverse conjugation by the real normalizer element $n$ acts on the coordinates of every Cartan point by the signed move $p$. The [rotation model](ProductRealRotationModel.md) gives a setting in which such moves can be determined. Here the argument uses only this coordinate identity.

Assume `R.IsConnectedRealPoints`, `R.IsCompactCartan`, a positive system $P$, `PreconnectedSpace` on the Cartan subgroup, and real linear independence of the frame forms. Write $w$ for the Weyl class of $n$, $wy$ for `rhoCoverWeylMap` applied to $y$, $a(y)$ for `F.coverFactor y`, and $\epsilon(w)$ for the imaginary signature `cartanWeylSignature`. The conclusion is

$$
 \epsilon(w)=\operatorname{orientation}(p),\qquad a(wy)=a(y).
$$

Indeed, `weylDenominator_rhoCoverWeylMap` applies because all roots are imaginary. Express the denominator on the cover in [frame coordinates](ProductRealFrameDenominator.md) and transform the coordinate denominator by `denominator_act`. Wherever that denominator is nonzero we obtain

$$
 a(wy)\operatorname{orientation}(p)=\epsilon(w)a(y).
$$

This equality holds on the [dense strong rotation locus](ProductRealRotationSeparation.md). The cover factor is continuous since it is the lifted weight with exponent zero. Both sides therefore agree everywhere. Evaluating at the identity and cancelling the common nonzero factor gives the first conclusion. Cancelling the orientation gives the second.

For a chamber $C$ and any move $b$, `RealizesMove.weightLift` now computes the pullback of the lift of $C.\mathrm{exponent}(b)$. The [chamber monomial formula](ProductRealAlternant.md) and `act_moveSubstitution` replace $b$ by `moveSubstitution p b` in the monomial. The unchanged cover factor gives exactly the corresponding lifted weight. No regularity of the argument $y$ is required in this last identity.

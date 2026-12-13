# Real twists of lifts to segment heads

`kpSegmentHeadLiftTwist` proves `KPSegmentHeadLiftTwistStatement`, the
real twist implication derived from Zou, *Local metaplectic correspondence
and applications* (2023), Proposition 3.14 (3), pp. 16–17 of 33.

First, `IsSegmentHead.twist_equiv` identifies the twist by $s$ of a head
of $\Delta$ with any given head of $\Delta$ twisted as a segment by $s$.
Twisting normalized induction twists all the inducing factors. Since the
real twists by $s$ and by the factor index $i$ commute by additivity,
these factors represent the members of the twisted segment in order.
The induced representations for these factors and for the representatives
chosen by the given head are therefore isomorphic. Twisting preserves the
irreducible head property, which transports along this isomorphism. The
two heads are equivalent by comparison with the same canonical head.

Next, `determinantNorm_eq_ofInstances` identifies the two determinant norms
used for the character identity and the segment construction by evaluating
the normalized absolute values at a nonzero determinant and unfolding the
order. Apply `IsKPCharacterLift.realPowerTwist` to the given lift, rewrite
the linear determinant norm, and use `IsKPCharacterLift.congr_right` with
the head equivalence for $s=nt$.

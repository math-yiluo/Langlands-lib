# The refined Frobenius relation on integral tuple points

The away-level relation in Kottwitz's virtual Frobenius construction is an
equality of orbits. Here the first leg has transporter \(1\), and the two
refined legs retain the transporters of the original legs. The lift to the
refinement is represented using the same away frame as the original point.
See Kottwitz, *Points on Some Shimura Varieties over Finite Fields*,
JAMS 5 (1992), §16, pp. 429–430.

`FixedTuple.traitRefinementDeckRelation` chooses an element \(u\) of the
target compact open from the orbit equality. In the chosen frame, virtual
Frobenius applied after the second transporter agrees with right translation
by the transporter of `normalInverseArrow`, which is \(u^{-1}\) in the tame
opposite group. Relative normality gives this arrow at the refined target.

The Lean proof uses `traitFrobeniusLevelIso` to turn the frame equality into an
isomorphism from the Frobenius pullback of the second refined tuple to the
first refined tuple translated by that arrow. The integral moduli map sends
isomorphic tuples to the same point and respects pullback and translation.
Thus applying the deck map after the first leg gives the same point as
precomposing the second leg with geometric-base Frobenius.

# Proof of cancellation in the nonrelevant case

`EndoscopicFamily.endoscopicIrrelevant` proves the auxiliary constant term
assertion of Mœglin–Waldspurger, vol. 2, VIII.3.3 (ii), pp. 962–963, under
the comparison and descent hypotheses in `EndoscopicIrrelevantStatement`.

At each point of the support region, sum the translated ratios by the
permutation in `CharacterPacket.translate`. Their sum is unchanged and is
multiplied by a scalar different from one. Hence it is zero, the step of
vol. 1, II.1.14 (22), p. 251. Move the sum of the transition functions
inside the distribution. Locality now gives zero. Grouping the lifted
indices by their projections multiplies the desired sum by a positive
integer, which can be cancelled over the complex numbers.

`Packets.cancel` applies this calculation after factoring out the common
coefficient in each block. The endoscopic sum tested against an obstructed
distribution is exactly this sum by `Coordinates.stableDescent` on each
ordinary lift. Induction on the dimension of the supporting Levi handles
the other tests. The kernel of evaluation at the endoscopic output contains
the smaller tests and hence their linear span. Finally, separation implies
that the auxiliary constant term vanishes.

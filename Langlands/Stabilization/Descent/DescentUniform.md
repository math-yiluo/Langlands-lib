# One set of auxiliary places for the Tamagawa evaluation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.7.16 and the first part of VII.8.1, pp. 915–916, use the first
evaluation of VII.7.2 and the volume computation of VII.7.10 to simplify
the terms in VII.5.9(2), p. 833. `DescentUniformStatement` gives this step
for a finite family indexed by `T`. The intended index is a pair of an
endoscopic datum and a relevant local representative. The rational lifts
`D t` and the finite auxiliary groups `U t W d` may depend on this pair.

`Row.transfer` is the transfer class times the sum of the factors indexed
by `J`. The target is `Tests.Q`, with stable orbital forms in the intended
application. `Row.First` is the eventual evaluation by the ratio of the
cardinality of the homogeneous parameter group `P` to the number of lifts,
times `descentAverage` of `DescentAuxiliary.summand`. This is the shape of
the last conclusion of `DescentPresentedStatement`. For an empty fibre it
requires eventual vanishing. `Row.Ratio` is the numerical conclusion of
`TamagawaRatioStatement` at each lift. Its constant is $C^{-1}$ as in VII.7.10
and VII.7.16. The rational and local component factors are subgroup indices,
and the covolume uses the supplied Haar measure and full lattice.

The first equality is the evaluation in the orbital quotient. The second
applies an arbitrary complex linear form there, in particular the form
induced by a stable unipotent distribution when available. The factors $C$
and $c[d_V]$ in VII.5.9(2) cancel $C^{-1}$ and the local component index.
`Volume.mass` is the remaining Tamagawa number divided by the rational
component index and the covolume. The inner average displays the character
weight and the transferred test separately. A single sufficiently large
$W$ containing $V$ works for all pairs and all linear forms.

The hypotheses supply the evaluations and identify the local coefficient
with the inverse local index on each lift. No such identification is needed
for an empty fibre. The statement does not construct the geometric data,
identify the parameter set, or assert the input distribution identity of
VII.5.9(2).

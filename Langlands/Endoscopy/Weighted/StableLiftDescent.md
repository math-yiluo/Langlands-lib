# Descent through the stable recursion

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.4
(p. 173), applies the trivial Levi datum case of §3.4(1) to the
sum \(J\). Each elliptic lift \(q\) contributes a sum \(S(q)\) of
stable Lie values. `EpsilonValues.value` is this inner sum with its
determinant and center index in `stableDescentCoeff`. Its weighted
sum over the lifts is definitionally `epsilonDescentSum`, as recorded
by `EpsilonValues.sum_eq`.

At a node \(i\) of a `StableTower` \(H\), `TrivialLiftRow` specifies
the trivial dual point, the two fixed-center equalities and an
enumeration of the elliptic lifts by the base point and the proper
parameters of \(H\). For the latter it identifies the ambient indices
with the recursion denominators. The Levi index is one because
the fixed Levi center is contained in the comparison subgroup.
The same calculation for the ambient center at the base point gives
coefficient one. Thus `TrivialLiftRow.expand` reindexes any weighted
lift sum as
\[
       f(1)+\sum_s [H.index(i,s)]^{-1} f(q_s).
\]
Here \(1\) denotes the base lift. The proof transports the sum along
the supplied equivalence, splits the sum over `Option` and uses the
two coefficient computations.

`StableLiftDescentStatement` isolates two consequences of the
recursion. If the raw values vanish throughout the tower, so do their
stable values, as used for the excluded cases in §6.1 (p. 158).
For the second consequence, suppose at every node that the raw value
equals \(J\) and that the inner sum at a proper lift agrees with the
base inner sum at its child. Then the stable value at each node equals
its base inner sum. This is the induction step of §6.4 formulated for
the whole tower, where the dimension decreases along each edge.
The hypotheses leave the geometric construction of the tower,
compatibility of the inner sums, vanishing of the raw values in the
excluded cases and the comparison with \(J\) to separate arguments.

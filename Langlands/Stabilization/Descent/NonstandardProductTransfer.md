# Passing from local stable orbital identities to the product formula

In *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.9,
pp. 831–832, Mœglin–Waldspurger pass from the local calculation of
III.5.2 (6) to a sum over tuples of representatives. The identity holds
on stable orbital integrals near the identity. This module formalizes
the product step for tests in exponential charts.

`B.Factors` specifies local indices $d_v(y)$ whose product is the
component index of the tuple, and two families of local Lie algebra
tests depending on the auxiliary local input. At each place define
$$
  T_v = \sum_y d_v(y)^{-1}\delta_v(y) T_{v,y}
$$
on auxiliary test classes, with values in first-side stable orbital
germs. `NonstandardProductTransferStatement` identifies the weighted
global map `B.total` with the tensor product of these $T_v$.

Two hypotheses connect this identity of linear maps to descent.

* `Orbital` chooses test representatives of the branch images of each
  local input. For every measured row at sufficiently small common
  parameter, the two designated local tests have stable orbital
  integrals equal to the weighted sum for the representatives.
  The neighborhood may depend on the place and input.
* `Products` requires the two descended stable classes of an auxiliary
  product test to have representatives extending the products of these
  local tests in the two exponential charts.

These hypotheses imply `B.Formula`, the compatibility used to detect
correspondence in VII.9.7. This implication requires neither a choice
of unipotent distributions on the local germ spaces nor their comparison.
The local transfer calculation and the geometric compatibility of
products and measures are inputs.

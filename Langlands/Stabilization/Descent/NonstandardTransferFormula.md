# Detecting nonstandard correspondence by auxiliary product tests

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.7 (2), p. 932, subtracts the first unipotent evaluation
from the second. The last paragraph passes from vanishing of this
difference to the correspondence of VI.5.6, pp. 698–699, by a lifting
argument from vol. 1, III.7.7, p. 408. The following criterion isolates
the role of the weighted transfer formula of vol. 2, VII.5.9, pp. 831–832.

For common parameters `G`, the subspace `G.matched C E` records two
stable test classes together with a tensor of first-side stable orbital
germs. Take the span of triples obtained as follows.

* Extend two products of Lie algebra tests matching near the nilpotent
  fibres in the two exponential charts. Take their stable classes and
  the pure tensor of orbital germs of the first family.
* Take any two tests with vanishing exponential germs and attach the
  zero tensor.

For a tuple $a$ of auxiliary local test classes let $t(a)$ be a chosen
global auxiliary test. `B.Formula C E L t` requires membership in this
subspace for the stable classes of both descents of $t(a)$ and the tensor
$$
  \sum_y \frac{\prod_v\delta_v(y_v)}{d(y)}
    \bigotimes_v T_{v,y_v}(a_v).
$$
Here $T_{v,y_v}$ is the local descent followed by transfer, and $d(y)$
is the component index supplied in `B`. This is a hypothesis on test
classes and orbital germs. It includes the compatibility needed for
the choice of measures. No coefficient evaluation occurs in it.

`NonstandardTransferFormulaStatement` assumes this formula, local
transfer in both directions with common parameters, extension and
support for the charts, stability of both unipotent coefficients and
finite stable nilpotent slices on both sides. Assume also trivial local
component groups and the separating operators of `NonstandardLocalLift`.
Then tensor correspondence is equivalent to vanishing of the discrepancy
on every $t(a)$. The construction of these tests and verification of
the geometric hypotheses for the auxiliary groups remain separate.

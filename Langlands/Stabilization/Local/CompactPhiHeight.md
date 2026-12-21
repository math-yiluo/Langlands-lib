# The compact map and ambient height multipliers

This is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.4(5)–(6), pp. 943–944, in height coordinates
with fixed measures. The map on compact tests is characterized by
`CompactSpectrum.Represents` as in VIII.1.3(ii). The hypotheses
`Matches`, `FiniteAtLevel` and `PaleyWiener` of `CompactPhi` give
the comparison, finiteness and spectral realization inputs.

`C` is the ambient height chart on the group in source coordinates.
The chart `A` measures ambient height on the Levi. Its height factors
as the Levi height of `D` followed by `p`. The ambient lattice is full
and the imaginary torus carries probability Haar measure. `lift` gives
the inducing parameter of an ambient imaginary twist in each family.
Two inputs specify the required compatibility from the local theory of
twisted weighted characters and parabolic induction.

* `WeightedTwists` gives the transformation of the original weighted
  character on a test cut to ambient height $y$. Translating by the
  lift of $\nu$ multiplies its value by $\operatorname{phase}_y(\nu)$
  when both evaluations avoid the common polar divisor. This is the
  support identity at the end of the proof of (5).
* `InducedTwists` realizes the trace at each parameter on compact
  representatives by the twisted distribution of an admissible
  representation of the Levi with an operator. The other traces along
  the ambient imaginary twists agree with `imaginaryTrace`, including
  the phase of the affine origin. The Haar measure on the Levi is fixed.

`CompactPhiHeightStatement` asserts for every linear map $T$ with the
defining compact trace identity that

$$
 \operatorname{orb}_j(T((b\circ H_C)f)) =
 b(p(\operatorname{ht}(j)))\operatorname{orb}_j(T f)
$$

for every function $b$ on the ambient lattice and every orbital index
$j$. It also asserts unique existence of a linear map on `C.ac` taking
values in `O.almost.Q` that agrees with $T$ under the inclusions and
satisfies the same law on almost compact tests.

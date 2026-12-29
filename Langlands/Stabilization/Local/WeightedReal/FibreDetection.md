# Detection by smooth weights on the real derived quotient

This is an analytic lemma for the fibre argument in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), II.1.10
(5), p. 215 and V.2.1 (6), pp. 496–497. The motivation is to recover
coefficients integrated in a central variable by varying compact tests
through multiplication by smooth functions of the derived coset.

Write \(X=G(\mathbb R)\), \(N=d(H(\mathbb R))\) for the real derived
subgroup. `IsFibreWeight` means a smooth real function \(b\) on the chart
with values in \([0,1]\) constant on each \(Nx\).
`FibreDetectionStatement` has two assertions.

* For every compact \(K\subset X\), the indicator of \(NK\) is a
  pointwise limit of such weights. At each point the weights eventually
  agree exactly with the indicator.
* Let \(Y\) be a locally compact Hausdorff space with a Borel measure
  positive on nonempty open sets. Take a finite family of continuous maps
  \(a_i:Y\to X\) and continuous integrable coefficients \(F_i:Y\to\mathbb C\).
  Suppose that \(Na_i(y)=Na_j(z)\) implies \(i=j\) and \(F_i(y)=F_j(z)\).
  If every fibre weight satisfies
  \[
    \sum_i\int_Y b(a_i(y)) F_i(y)\,d\nu(y)=0,
  \]
  then every coefficient vanishes everywhere.

The first assertion comes from separating compact sets by smooth
functions of the derived coset. Dominated convergence then permits
localization to the saturation of the image of any compact neighbourhood
in a single family member. A real linear functional positive on a
nonzero value gives a strictly positive integral after such a localization.
For central translation the intended maps are \(c\mapsto cx_i\) with the
\(Nx_i\) in different central orbits. The hypotheses on the coefficients
are explicit and include integrability.

# Stable descent at a measured auxiliary node

`TwistedStableComparisonStatement` specializes the argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.2, pp. 972–973, to the [measured subtraction](TwistedSubtraction.md)
and the [projected height chart](TwistedStableChart.md). The conclusions
are the factorization in VIII.2.2 and the stability in VIII.2.5 at a
specified node under the comparison hypotheses.

## Two recursions

Fix the same auxiliary Levi \(Y\) at every node. Let \(O\) be a chart
realizing the bottom character average. `ProjectedTheta` specifies the
input maps \(\phi\) to its almost compact quotient. Each compact map
`sys.cφ l g` takes an auxiliary character test at \(g\) to an ordinary
orbital class at \(l\). On strict inclusions it commutes with the upper
compact map on centrally projected representatives. This compatibility
does not imply that `sys.cφ l g` annihilates the input orbital kernel.
As in VIII.1.3(ii), VIII.1.4(2) and VIII.1.5(1), the recursion is imposed
on all test representatives and the corrected expression factors through
the input orbital quotient. `projected` takes its value at the greatest
Levi of each node. Apply the stable subtraction of VIII.2.2(1) to this
family to obtain `theta`.

The second recursion is the subtraction of VIII.2.5 on the ordinary
compact integrals constructed on the measured tree. `extended` extends
each ordinary term linearly to the full dual for the domain of the
link lemma. All evaluations used in the comparison lie in the stable
geometric subspace, where the extension agrees with the measured term.

## Hypotheses and result

`MeasuredComparison` records the following assumptions at node \(i\).

* For each stable geometric distribution, the principal expansions,
  assembly and Levi identifications in [the stable link](StableLink.md)
  of VIII.4.1(ii) hold for the specified lower forms \(Q\) and maps
  \(\theta_l\). The bottom map is `theta` followed by \(j\), and at
  regular stable evaluations its bottom form after \(j\) evaluates
  the almost compact class in \(O\).
* The spectral input of VIII.1.8 and VIII.2.4 uses a full lattice,
  probability Haar measure on its real torus, and chamber data with
  compatible roots, weights and denominators. The projected ordinary
  row satisfies the pole and vanishing conditions on deep contours.
  Deep shifts exist for each input at \(i\).
* The given spectral tests are regular on compact classes. On compact
  classes killed by the given constant terms, evaluation of the tests
  at zero separates from zero. This is an explicit hypothesis modelling
  the use of cuspidal separation in VIII.4.2, p. 973. In the 2016 edition
  XI.4.2, p. 1275, concerns globalization. The spectral criterion in
  XI.5.2(i), p. 1284, for the quasi-split inner case with trivial character
  requires vanishing against all stable tempered representations. To
  apply it using elliptic tests on the cuspidal subspace one also needs
  the reduction by induction from proper Levi subgroups.
* On the kernel of the stable projection at \(i\), the higher Levi
  maps vanish and `theta` is killed by the constant terms. These are
  the inductive inputs following stable descent in VIII.2.3.

Then `theta` factors uniquely through the stable projection \(\pi_i\).
For every stable geometric distribution \(d\) and ordinary auxiliary
class \(x\), the lifted stable row at \(\pi_i x\) equals the measured
subtraction on \(x\). In particular that subtraction depends only on
the stable class. Compact support of the ordinary integrals at regular
evaluations and finiteness of the relevant heights follow from the
geometric construction and are not additional hypotheses.

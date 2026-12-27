# Central orbital cutoffs at projected heights

Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.2.2, pp. 957–958, define stable theta in (1) and
then give its central version. The remark on p. 958 uses compact
cutoffs pulled back to the auxiliary group. See VIII.2.4, first
paragraph on p. 960, for the Schwartz property and VIII.3.6,
pp. 965–966, for the elliptic calculation following (1). This module
derives a coefficient estimate for such cutoffs. The decay on quotient
heights is motivated by Arthur, *A stable trace formula III*, §4,
proof of Lemma 4.3, pp. 56–57.

Let $O$ have heights in $\Gamma$ and let $P$ be the image of the
central subgroup $Z$ under the linear height map. Use the inverse
character convention for central tests and a set $S$ of indices for
compact central classes. `quotientComponent` restricts an almost
compact central class to one $q\in\Gamma/P$ by choosing a lift
and applying `centralComponent`. On $i\in S$ its value is
$$
  1_{\{q\}}([H(i)])\,x(i).
$$
Indeed equality in the quotient is membership in the central saturation
of the lift. Orbital separation therefore identifies this component
with the cutoff at any lift (`quotientComponent_mk`).

`centralHeightClasses` is the submodule on which the evaluations of
these compact components by every linear form in a specified set
$\psi$ belong to `rapidSequences` on $\Gamma/P$.
`CentralTheta.mem_centralHeightClasses` proves membership of the central
stable theta output on any compact central input under the following
hypotheses.

* The recursive maps, changes of tests, central subgroups and measures
  satisfy the hypotheses of `CentralTheta.rapid`. The auxiliary lattice
  is discrete and full, and the real parameter torus has Haar probability.
* For the chosen ordinary family, each matching form gives
  `IsWeightedFourier` on the projected components of the initial maps.
* Each form in $\psi$ pulls back under `centralOrbitalProjection` into
  this ordinary family.

The pullback satisfies the matching character law by translation of
compact tests. Apply `CentralTheta.rapid` to the chosen section and
cancel the positive volume of the kernel of central height by
`rapid_centralComponent_iff`.

Finally, take an `AuxiliaryHeight` with linear projection $F:E\to V$
on finite-dimensional real normed spaces and $\Gamma$ discrete in $E$.
`projectedComponent` at $y$ sums the quotient components over the finite
fibre above $y$. Only $[H(i)]$ can contribute, giving
$$
  1_{\{y\}}(F(H(i)))\,x(i).
$$
`decreasing_projectedComponent` moves each linear form through the
finite sum and applies `AuxiliaryHeight.decreasing_sum`. For $x$ in
`centralHeightClasses` and a form in $\psi$, the resulting values are
rapidly decreasing on any subgroup of $V$.

# Multiplication by smooth functions of an invariant parameter

For an archimedean orbital space $A$, support set $S$, and regular
parameter map $r$ with values in a real normed space $P$,
`ArchOrbital.SmoothParameter` combines two properties.

* `cut` gives the cutoff criterion for germs as $r$ approaches zero.
* `multiply` realizes the product of the orbital values of any element
  of the quotient by $m(r(i))$, for every smooth $m:P\to\mathbb C$,
  as the orbital values of another element of the quotient.

In `ArchTest.Space.smoothParameter`, the parameter is $\tau$ downstairs
and $S$ is its zero fiber upstairs. The parameter space is finite-dimensional.
The cutoff criterion uses `Space.cutoffs`, with compact projected supports
and the hypotheses on smoothness and test multiplication. For a representative
$f$ and projection $p$ take $g=(m\circ\tau\circ p)f$. At index $i$, the
difference $g-m(r(i))f$ vanishes on the parameter fiber, hence has zero
orbital evaluation there by `OnFibers`.

`ArchIntegrals.invariant_parameter` applies this to the normalized twisted
orbital integrals when $\tau$ is smooth and constant on the regular twisted
orbits. `upstairs_parameter` uses the parameter pulled back through the
auxiliary projection. `stable_parameter` further assumes equality of the
projected parameter on geometrically conjugate regular elements. This lets
each summand in a stable orbital integral use the same scalar.

These lemmas implement a step in the invariant cutoff argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.2, pp. 121–124. They assume the given parameter and do not
identify its zero fiber with a specific semisimple support or prove
continuity of the multiplier operator on the quotient.

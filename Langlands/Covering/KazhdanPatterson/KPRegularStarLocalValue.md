# Local values from a comparison of distributions on regular star tests

Work over a characteristic-zero nonarchimedean local field. Write $p$ for the
projection of the twisted extension, $x^*$ for the corrected star of $x$ and
$\Delta$ for the Weyl factor. Suppose $x^n$ is regular semisimple. Take a
bi-invariant Haar measure $\mu$ on the linear group and a Haar measure $\nu$
on the cover. Assume there is an open neighborhood of $x^*$ on which $p$ is
injective and $\mu(p(J))=\nu(J)$ for every subset $J$.

`KPRegularStarLocalValueStatement` assumes a linear distribution $\Theta$ with
local values $b(t)$ at all $t^n=x^n$. For every covering test $\tilde f$
supported over regular semisimple matrices whose determinant is an $n$th
power, suppose its star pullback $f$ is a test satisfying
$\widetilde\Theta(\tilde f)=C\Theta(f)$. Then the covering distribution
$\widetilde\Theta$ has local value at $x^*$ relative to $\nu$ given by
$$
\frac{C}{\Delta(x^n)|n|_F^r}\sum_{t^n=x^n}\Delta(t)b(t)\varepsilon(x^*/t^*).
$$
The comparison is a hypothesis, and $C$ may be any complex number.

`kpRegularStarLocalValue` shrinks the neighborhood to a compact clopen set
satisfying the support conditions, using openness of the determinant-power
subgroup and the regular locus. `kpRegularStarDistribution` evaluates the
linear side for indicators projecting into a sufficiently small neighborhood
of $x^n$. Volume compatibility and the assumed scalar identity give the
formula for each such indicator. `kpLocalValueOfIndicators` then expands
any test supported in the smaller neighborhood as a finite sum of multiples
of indicators of its nonzero fibers. These fibers are compact clopen and
remain inside the neighborhood, so linearity gives `HasLocalValue`.

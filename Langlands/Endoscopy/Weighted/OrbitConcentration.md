# Detecting an induced distribution on selected orbits

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.7, pp. 199–203, the distribution induced to an
intermediate Levi is expanded using points in the induced orbit. This
restriction matters when comparing root coefficients in (11). The
following criterion for such a restriction is a derived measure argument.
It uses the local geometric distributions of I.5.1, pp. 119–120, in
the test quotient of `OrbitalSpace`.

## Integral hypothesis

`O.Concentrated τ V` means that the pullback of $\tau$ to the space of
Schwartz–Bruhat functions has a presentation
$$
  \tau(O.\mathrm{test}(f))=\int_T f(z(t))w(t)\,d\mu(t).
$$
The integrand must be integrable for every test and $z(t)$ must lie in
$V$ almost everywhere. The density includes any character and measure
factors. The set $V$ may have boundary orbits outside it. In particular,
concentration and topological support in $V$ are different conditions.

## Restriction to a union of orbits

Fix a class $y$ and an invariant subset $V$ of its fiber. The group
is sigma compact and its action is continuous, so each orbit is sigma
compact. Finiteness of the orbit set on the fiber implies the same
for $V$ and its relative complement. Exhaust each by an increasing
sequence of compact sets. At each step a clopen set contains the first
compact set and misses the second. This uses zero-dimensionality of the
locally compact Hausdorff totally disconnected point space.

For a given test $f$, `cut_sequence` multiplies it by these clopen
indicators. The resulting tests $a_n$ satisfy $|a_n|\leq |f|$. They
are eventually equal to $f$ at each point of $V$ and eventually zero
at each other point of the fiber. Dominated convergence gives
$\tau(O.\mathrm{test}(a_n))\to\tau(O.\mathrm{test}(f))$ under the
integral hypothesis. For a point integral, `tendsto_at_orbit` gives
the limit by the same argument on its centralizer quotient.

Suppose that $\tau$ is geometric at $y$, that the character is unitary,
and that the label space is locally compact Hausdorff and totally
disconnected. The existing orbital spanning result puts $\tau$ in the
span of all the chosen relevant point values at $y$. If $f$ annihilates
the selected point values, and all relevant points of $V$ qualify for
selection, evaluation on $a_n$ tends to zero on each generator. On
$V$ this follows from the assumption on $f$, and outside $V$ from the
cutoffs. It follows by linearity for $\tau$. Uniqueness of the limit and
`mem_span_selected_iff` prove `PointMeasures.span_of_concentrated`.

`ConstantTermRows.detected_of_concentrated` applies this argument to
the dual of a normalized constant term. Localization supplies geometric
membership. A concrete application still needs the integral formula,
almost everywhere membership in the specified union of orbits, and
the required point formulas on that union.

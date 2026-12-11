# Closed-chamber growth of normalized induced coefficients

`inducedClosedChamberGrowth` proves the upper exponential rate in
`InducedClosedChamberGrowthStatement`. Pairing the given trace dual with
the trace dual of each positive root of the standard parabolic shows
that the inducing parameter lies in its open chamber. The inclusion of
split parts puts it in the closed chamber of the specified minimal pair.

Start with `inducedCoefficient_majorant`. In the Iwasawa factorization
of a group element, right multiplication by a fixed \(g\) adds the
Iwasawa logarithm of \(kg\), where \(k\) is the element's compact
factor. The weight of this shift is bounded by compactness, uniformly
in \(k\). The trace bound `traceForm_projection_le_of_closed` controls
the parameter on the unshifted ray. The remaining half-sum weight
integrates to the ambient spherical function \(\Xi\).

The restricted root basis transfers the closed chamber inequalities
to the coordinates of `sphericalXiChamberPolynomialBound`. The
half-sum in that bound equals the half-sum of the specified minimal
pair, and Cartan length scales linearly for nonnegative ray parameters.
Taking the norm of the complex exponential in the statement cancels
the trace-dual rate and the half-sum rate against the bound. The
remaining polynomial times \(\exp(-\varepsilon t)\) is bounded
eventually because \(t^n\exp(-\varepsilon t)\) tends to zero for
every natural degree \(n\) and every \(\varepsilon>0\). This argument
uses the closed-chamber inequalities at every step on the given ray,
including on chamber walls.

The compact-model majorant is from Borel–Wallach, *Continuous
Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition (2000), IV.4.8, pp. 85–86. The minimal-pair
Iwasawa convention is from IV.1.1, p. 75, and the spherical estimate
is IV.1.6(1), p. 77.

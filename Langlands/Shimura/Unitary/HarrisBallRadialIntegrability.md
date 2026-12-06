# Exponential normalization of Harris radial integrals

For \(m>0\), the Harris radial density on \(t\ge1\) is bounded above
and below by positive multiples of \(e^{2mt}\). A continuous coefficient
is integrable to the \(p\)-th power against the radial measure if and
only if \(e^{2mt/p}\) times the coefficient is in \(L^p(1,\infty)\).
Continuity of the density and coefficient supplies the integral on
the compact interval from zero to one.

`IsHarrisBallRadiallyTempered` requires the radial bound at each
\(p>2\). For \(0<\eta<m\), take \(p=2m/(m-\eta)\) to obtain the
unweighted \(L^p\) bound for \(e^{(m-\eta)t}f(t)\). Its norm must
be at most one at arbitrarily late points because a positive constant
has infinite integral on any tail. Taking \(\eta\) as small as desired
gives the pointwise bounds used in the scalar linear equation.

Given a positive degree \(k\), take \(\eta<k\) as well and use
Hölder's inequality with \(q=2m/\eta\). The extra factor
\(e^{-(k-\eta)t}\) belongs to \(L^q\), so \(e^{(m-k)t}f(t)\) belongs
to \(L^2\). This handles the positive-root forcing terms in the
normalized coefficient equations.

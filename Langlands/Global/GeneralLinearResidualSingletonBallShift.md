# A truncated contour shift of a singleton

Mœglin and Waldspurger move one singleton relative to the later intervals
in *Le spectre résiduel de GL(n)*, §III.6, pp. 659–660. Their crossing
hyperplane for a later interval has equation \(s_t-s_{\mathrm{first}(h)}-1=0\).
Formula (3) integrates the coefficients on these hyperplanes. The identity
here gives the finite-radius contour calculation for a supplied numerator
and a finite family of these crossing factors.

Let \(m\) give the interval lengths, \(d\) the block ranks, and \(x\) the
real rank-weighted centre vector. In `IntervalCentreEuclideanSpace m d`,
take a unit vector \(u\) along which each difference from the singleton
centre to another centre has slope \(c>0\). Such a direction is supplied
by `exists_unit_intervalCentreDirection` when another interval is present
and the total rank weight is nonzero. The orthogonal coordinates give
complex lines \(x+iw+\zeta u\), with \(w\perp u\). Write \(L_h(w)\) for
the real difference of the \(t\)- and \(h\)-centre coordinates of \(w\).
Since the first exponent of interval \(h\) is \((m_h-1)/2\), the factor on
the line is \(c(\zeta-q_h(w))\), where

\[
q_h(w)=\frac{(m_h+1)/2-(x_t-x_h)-iL_h(w)}{c}.
\]

`setIntegral_singletonBallShift` uses the subset of roots with real part
strictly between the walls. The real centres of the candidate intervals
are distinct and have pairwise distance less than \(1/2\).
`singletonCrossing_injOn_of_close_re` then gives distinct real parts
for their roots. Each height \(-L_h(w)/c\) is a continuous linear form, so
`ae_linearHeights_ne_ballEndpoints` excludes coincidences with the
horizontal boundaries for almost every \(w\) in the transverse ball.

The proof absorbs the exterior factors and the slopes of the interior
factors into the holomorphic numerator. The exterior factors are
nonzero on each closed slice rectangle because no root lies on either
wall. It applies `setIntegral_closedBall_sub_eq_indexedResidues` with the
resulting monic interior factors and restores the original factors in the
coefficients. The coefficient at \(q_h(w)\) is the supplied numerator
evaluated there divided by \(c\) times the product of all the original
factors with index different from \(h\).

The theorem assumes slice holomorphy almost everywhere and integrability
of both face integrands and of the two horizontal segment integrals.
With Euclidean volume on the imaginary centre space and its orthogonal
complement, the right vertical integral minus the left, each multiplied
by \(i\), equals \(2\pi i\) times the integral of the crossed
coefficients plus the top horizontal integral minus the bottom one.
The coefficients are restricted to the heights strictly inside each
ball section. This identity uses a finite radius and Euclidean volume.

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. 22 (1989), 605–674,
§II.2, pp. 646–647, and §III.6, pp. 659–660.

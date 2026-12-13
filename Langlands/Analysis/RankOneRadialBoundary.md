# The rank-one radial boundary condition

In the invariant quadratic coordinate \(q\), the rank-one radial
operator \(4q\,\partial_q^2+6\,\partial_q\) has formal transpose
`rankOneRadialTranspose`, namely \(4q\,\partial_q^2+2\,\partial_q\).
The formula has this normalization for the quadratic form on a
three-dimensional rank-one Lie algebra.

`deriv_eq_of_rankOneRadialTranspose` takes a weak inhomogeneous radial
equation through \(q=0\). Its two normalized densities in the
coordinates \(q=\pm t^2\) extend as \(C^2\) functions and satisfy their
ordinary equations on the two open intervals. The weak equation is
tested against one function that is nonzero at zero and vanishes with
its derivative at the two outer endpoints. The conclusion identifies
the first derivatives of the normalized densities at zero.

The proof uses the chain rule for \(\varphi(\pm t^2)\). The Jacobian
on each half interval cancels the normalizing factor of \(t\) in
the density. Green's identity expresses the resulting integral as
a boundary value. The composed test has derivative zero at \(t=0\),
so the boundary value is twice the first derivative of the density
times \(\varphi(0)\). The opposite orientations of the two half
intervals give the difference of those values.

This is the one-variable integration-by-parts step for the odd
normal derivative condition in Harish-Chandra, *Invariant
eigendistributions on a semisimple Lie algebra* (1965), Lemma 18.
The weak equation, normalized ordinary equations, and interval
integrability are hypotheses of the theorem.

## Continuous normalized sources

`deriv_eq_of_rankOneRadialWeak` also obtains matching without assuming the
ordinary differential equations. Suppose that $F_\pm(t)=t\theta(\pm t^2)$
and $H_\pm(t)=t\,\mathrm{rhs}(\pm t^2)$ on $0<t<R$, with $C^2$ extensions
of the first pair and continuous extensions of the second pair to the line.
For each $0<r<R$ assume the weak equation on $[-r^2,r^2]$ for a $C^2$ test
of modulus at most one, equal to one at zero, with value and derivative zero
at both endpoints. The tested integrand must be interval integrable.

This variant follows by keeping the errors in Green's formula. For sign
$s=\pm1$ put $G_s=F_s''-s H_s$. The quantity `rankOneRadialBoundaryError` is

$$E_s=\int_0^r G_s(t)\varphi(st^2)\,dt.$$

`integral_rankOneRadialTranspose_with_error` gives the oriented integral from
zero to $sr^2$ as $2(F_s'(0)\varphi(0)+E_s)$. The preceding exact formula is
the zero error case. Subtracting the two identities gives
$F_+'(0)-F_-'(0)=E_--E_+$. Each error is bounded in modulus by $r$ times
a bound for $|G_s|$ on $[0,R]$. Letting $r$ decrease to zero proves equality.

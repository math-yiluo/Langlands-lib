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

# Smooth local densities for elliptic weak solutions

In a finite-dimensional real inner-product space with its Borel
structure and canonical volume, let a coordinate scalar differential
operator have smooth coefficients on the open test domain \(\Omega\).
Assume a distribution on \(\Omega\) annihilates the operator's action
on tests. On any open subset of \(\Omega\) where the operator is
elliptic, the distribution has a smooth local density for this volume.
More precisely,
`HasSmoothLocalDensityOn` provides, at every point of the subset,
an open neighborhood and a globally smooth function representing all
the tests supported in that neighborhood.

On a compact subset of the elliptic region, the proof multiplies the
coefficients by a smooth cutoff equal to one there. This yields globally
smooth coefficients with the same principal symbol on the compact set
and the same action on tests supported there. The rapid-decay estimate
and Fourier recovery give a smooth density for localization by any
smooth test supported in that compact set. A ball cutoff equal to one
near the chosen point then gives the local density.

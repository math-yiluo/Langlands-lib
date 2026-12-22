# Descent of cochains with prescribed differential

The inflation argument for `LocalDuality.torusSplitting` extends to
cochains whose differential is inflated from a normalized factor set.
`KottwitzDescent.descend` assumes that the restriction of the cochain to
the kernel of the quotient map is principal. Divide out that coboundary.
The cochain is now trivial on the kernel, and multiplication on the right
by a kernel element leaves each value unchanged. Multiplication on the
left shows that each value is kernel-fixed. Lift these values through the
given injection from the quotient coefficients and use equivariance and
injectivity to read off the differential on the quotient.

`principal` recovers a trivialization over the quotient when an inflated
cochain is principal. Its value at the identity shows that the trivializing
element is kernel-fixed.

`restriction` supplies the kernel hypothesis for the points of a torus
split by the intermediate field. Transport the locally constant cochain
to the relative Galois group, on which it is a cocycle. The open identity
fiber contains the subgroup of a finite subextension, so split Hilbert 90
applies. Transport the resulting trivialization back to the original points.

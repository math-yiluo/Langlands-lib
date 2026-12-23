# Spherical convolution on sections with general Levi coefficients

`IsFixedSection` combines normalized parabolic covariance and right
invariance by an open subgroup. For compact open level, the value at the
identity is fixed by the intersection with the Levi because the half
modulus is trivial there. Under the Iwasawa decomposition, every value
therefore lies in the smooth part of the Levi representation.

`IsFixedSection.integral` treats any element of the compact open Hecke
corner. Suppose intertwiners from the smooth part to a model separate
vectors, and the corner element acts by a scalar on the level invariants
of the normalized induction of that model. The same scalar gives the
convolution integral of every algebraic linear functional on the section,
at any argument. The proof adapts `Unramified.standard_integral_of_separating`
to the covariance representation of a closed semidirect triple. It lifts
the section to smooth values, transports separation through covariance
and smooth induction, and uses `integratedAction_dual` after evaluation.

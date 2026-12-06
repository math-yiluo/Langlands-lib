# Hilbert space transport of Harris representations

`RealRepresentation.transport` conjugates the action of a Harris real
representation by a continuous complex linear equivalence of Hilbert spaces.
It carries compact-finite vectors to compact-finite vectors by mapping the
finite-dimensional orbit spans. The resulting linear equivalence conjugates
the Lie action. Pulling back linear functionals gives the Harish-Chandra
module conditions, and composing the exponential orbit with the Hilbert
space equivalence gives its derivative.

If the equivalence is isometric, the matrix coefficients agree under
transport. This preserves unitarity and the \(L^2\)-coefficient condition
on the norm-one group. The real centre has the same scalar action, and
the universal property of the enveloping algebra carries the
infinitesimal character across the conjugation of the Lie actions.
`RealRepresentation.exists_isPacketMember_ulift` uses the lifted inner
product and the canonical linear isometry to obtain a packet member in
any carrier universe from one in universe zero.

# The twisted fixed algebra is a form of the cyclic norm commutant

Over a cyclic field extension, the \(l\)-th power of the twisted adjoint
is conjugation by the cyclic norm. Its fixed matrices are precisely the
matrices commuting with that norm. The twisted adjoint preserves the
commutant and restricts there to a semilinear automorphism of period
dividing \(l\). Every fixed matrix of the original adjoint lies in the
commutant, so the two adjoints have the same fixed algebra.

`twistedFixedBaseChangeEquiv` uses cyclic Galois descent for the restricted
automorphism. It identifies the scalar extension of the twisted fixed
algebra with the matrix commutant of the norm. In matrix coordinates it
maps a pure tensor to scalar multiplication. This applies to every cyclic
norm, including semisimple norms with repeated eigenvalues.

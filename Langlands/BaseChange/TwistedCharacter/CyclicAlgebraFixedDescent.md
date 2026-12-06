# Galois descent for a cyclic semilinear algebra automorphism

Over a cyclic field extension, the powers of its generator enumerate the
Galois group. An algebra automorphism semilinear for that generator induces
a Galois action when its period divides the extension degree. Congruence of
exponents modulo the degree makes the action independent of representatives.
The fixed algebra of this action equals the fixed algebra of the single
automorphism.

`cyclicFixedAlgEquiv` applies `SemilinearAlgAction.descentAlgEquiv` to this
action. It identifies the scalar extension of the fixed algebra with the
original algebra, by sending a pure tensor to scalar multiplication. This
form of descent applies when a twisted adjoint becomes periodic upon
restriction to the commutant of its norm.

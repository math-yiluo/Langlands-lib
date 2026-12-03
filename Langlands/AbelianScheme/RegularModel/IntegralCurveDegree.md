# Degrees of invertible sheaves on proper integral curves

In dimension at most one, a proper closed subset of an integral scheme
has finitely many points. A closed subscheme supported there is finite
over the ground field. Its invertible sheaves have Euler
characteristic equal to the dimension of its ring of global functions.

The Euler-characteristic calculation for an effective Cartier ideal
uses the short exact sequence on tensoring the ideal sequence by an
invertible sheaf. It identifies the degree of the dual ideal with the
dimension of the functions on the divisor.

To prove additivity for arbitrary invertible sheaves, the proof uses
ampleness on proper curves and generation by global sections after
twisting. A nonzero section of an invertible sheaf on an integral
scheme has effective Cartier zero scheme. For a common sufficiently
large power of an ample sheaf, both that power and the twist of the
given sheaf have such sections. Comparing the two divisor Euler
characteristic identities yields additivity of degree.

`integralCurvePicDegree` packages this additivity as a homomorphism
from the Picard group, with tensor product written additively, to the
integers.

This is the degree used in the Stacks Project, *Semistable Reduction*,
Lemmas 9.6–9.7. It applies to the singular integral components of a
regular model's closed fibre.

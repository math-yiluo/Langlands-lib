# The two zeta actions on a cuspidal representation

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaActions`
constructs ordinary and Fourier-transformed zeta endomorphisms at complementary
exponents for an admissible irreducible absolutely cuspidal representation of
the units of a central simple p-adic algebra of degree `n`. The algebra has
its module topology, and both the algebra and the units have their Borel
σ-algebras. The Fourier transform uses a nontrivial continuous unitary
additive character and a regular additive Haar measure.
`HasZetaActionPair` records the weak integral formulas and the convolution exchange relation
`Q(Φ) P(Ψ) = P(Φ) Q(Ψ)`. The existence theorem takes the corresponding
absolute Mellin convergence for all additive Schwartz–Bruhat tests as input.

Each test is invariant on the left under an open subgroup of the unit group.
Local constancy and compact support give uniform invariance near the identity
on the support, and inverse translations extend it to the whole algebra.
Intersecting with the open kernel of the reduced norm order also makes the
weight invariant. The Fourier translation formula gives right invariance of
the transformed weight for this subgroup, which becomes left invariance
under inversion. Thus `WeakZetaAction` constructs both operators.

The elementary coefficients `simpleCoefficient` are obtained by zero extension
from the unit group. For each such coefficient, compact scalar support and the
convergence hypotheses give the product-integral equality in
`integral_unitMellin_convolution_exchange`. The composition formula for the
weak actions translates it into equality of the paired endomorphisms.
Smooth dual separation gives equality of the endomorphisms themselves.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, Proposition 4.4(3), printed pp. 49–52, and
Proposition 5.6, printed pp. 66–67, compare products of the ordinary and
Fourier-transformed operators. The construction above obtains those
operators from the actual scalar integrals, using the local constancy of
tests and admissible smooth biduality.

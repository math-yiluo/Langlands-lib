# Quadratic auxiliary fields over the base of a cubic extension

Let \(B/F\) be a cubic extension of number fields and \(T\) a finite set of finite
places of \(F\). `cubicPlaceQuadraticAuxiliary` proves
`CubicPlaceQuadraticAuxiliaryStatement`. It constructs a quadratic subfield \(E\)
of a separable closure of \(F\). In any common number field extension \(M\) of
\(B\) and \(E\) over \(F\), the local degree of \(M/B\) is even at every place
of \(M\) above a place of \(B\) lying over \(T\). All places involved are finite:
they are height-one primes of the rings of integers, and the local degree is the
degree of the extension of adic completions. The statement says nothing about
archimedean places.

At each selected place of \(F\), the sum of the ramification-inertia products
of the places of \(B\) is three. If any ramification index is even, then all
inertia degrees are odd. An even ramification index and an even inertia degree
would contribute at least four, whether they occur at one place or two.

The Chinese remainder theorem prescribes two coefficients of a monic quadratic.
Where all ramification indices in \(B\) are odd, the linear coefficient is
zero modulo the square of the prime and the constant coefficient has valuation
one. At the other places the reduction is a monic irreducible quadratic, obtained
from a degree-two extension of the finite residue field. A root of the resulting
polynomial generates \(E\). At an added finite place, the same prescriptions
force an even local degree in \(E/F\), which gives the lower bound two on its
global degree.

At a place with the first prescription, the root equation forces twice the
valuation of the root to equal the ramification index over \(F\). At a place
with the second, the residue of the root has a quadratic minimal polynomial over
the base residue field. Thus in \(M/F\) the pertinent index or degree is even.
Multiplicativity in towers and oddness of the corresponding factor in \(B/F\)
give the even relative local degree in \(M/B\).

This is an internal derivation of the local field choice used for trialitarian
groups by Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994),
§6.5, in the argument on printed p. 333 (PDF p. 343) that establishes
Proposition 6.14(2), stated on printed p. 334 (PDF p. 344).
The proof uses the fundamental identity, the ring of integers and the actual
adic completion degrees.

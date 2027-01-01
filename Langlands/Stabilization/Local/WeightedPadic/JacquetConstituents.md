# Ordinary constituents sufficient for opposed twisted Jacquet spectra

`ConstituentReduction` is an internal implication from `OrdinaryExponents` to
`OpposedExponents` of `OpposedJacquet`. This file states the implication.
It isolates the question about ordinary representations from the passage to
twisted distributions.

`ordinaryJacquet Q τ` is the normalized Jacquet functor for the parabolic,
Levi and radical specified by $Q$, applied to the underlying smooth
representation of the tempered pair $τ$. It is a representation of the
rational points of the Levi source. `ActsIn z s B` means that the central
point $z$ acts on all of $B$ by a single scalar in $s$.

For each proper chart $Q$ between sources with admissible characters,
`OrdinaryExponents` asks for a second chart $R$ with the same Levi embedding
and twisting origin, and a central point $z$ of the Levi. The two choices must
work simultaneously for all tempered inputs with irreducible underlying
representation. For every admissible irreducible smooth subquotient of the
ordinary Jacquet module for $Q$, either the subquotient is tempered in the
normalized exponent sense or $z$ acts by a scalar of modulus less than one.
For every such subquotient for $R$, the scalar has modulus at least one.

The motivation is the expected behavior of exponents along a strict chamber
ray and its inverse. The formulation uses all ordinary irreducible factors so
that a finite-length filtration can be used to compute the twisted trace.
A scalar action then gives a translation eigenvalue, and a tempered factor
with a nonzero twisted intertwiner can contribute to the tempered span.

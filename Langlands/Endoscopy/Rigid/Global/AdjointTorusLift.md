# The simply connected lift in torus coordinates

Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, §4.2, uses a common lift \(s_{\rm sc}\) and a separate
factorization of the central adjustment at each place. This module supplies
the lattice calculation for an adjoint quotient \(p:G\to Q\), with a choice
of maximal tori on which \(p\) restricts to a homomorphism.

Write \(Y,A\) for their geometric cocharacter lattices and \(R,R_Q\) for
the respective coroot images. `adjointLattice` is the map \(P:Y\to A\).
The central fppf quotient identifies the simply connected derived covers
and their inverse image tori. Applying the cocharacter functor gives the
commuting square `corootComparison`. Injectivity of the target coroot map
then gives injectivity of \(P\) on \(R\), and surjectivity of the comparison
gives \(P(R)=R_Q\). The argument allows a positive dimensional center.

Since \(Y\) is torsion free, `DualTorusLift` gives, for a character \(s\) of
\(Y\), a character \(t\) of \(A\) with \(t(Px)=s(x)\) on \(R\).
`exists_adjustmentFactors` works with **any fixed** such \(t\). For every
character \(z\) trivial on \(R\), it factors \(zs/(t\circ P)\) through
the product of \(A\) and the torsion-free quotient of \(Y/R\).

The first factor kills \(R_Q\) by the surjectivity just proved. In
characteristic zero `scFactor` descends it to \(A/R_Q\) and transports it
to the default presentation of \(\pi_1(Q)\) using the comparison over an
algebraic closure. `scFactor_apply` verifies that evaluation back in the
given presentation recovers exactly the first factor. This is the central
character calculation on the dual simply connected side.

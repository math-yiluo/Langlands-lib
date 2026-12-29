# Saturating the integral matrices under conjugation

`Langlands.Endoscopy.Transfer.Exponential.IntegralConjugacyStatement` concerns
all square matrices of size $n$ over a nonarchimedean local field $F$, including
singular matrices. Write $O$ for its valuation ring. The set of matrices whose
characteristic polynomial belongs to $O[X]$ is open and closed in matrix space.
A matrix $A$ belongs to this set exactly when some $u\in\mathrm{GL}_n(F)$
satisfies $u A u^{-1}\in M_n(O)$.

This is an internal linear algebra criterion. The coefficients are continuous
polynomial functions, and only finitely many can be nonzero. The characteristic
polynomial of an integral matrix has integral coefficients and is invariant
under similarity. In the other direction, Cayley–Hamilton makes $O[A]$ finite
over $O$. Applying this algebra to the standard lattice gives a full lattice
preserved by $A$, and a basis of that lattice gives the desired coordinates.

For a nonzero scalar $t$, applying the criterion to $t^{-1}A$ describes the
union of all conjugates of $t M_n(O)$ by a clopen condition. Such unions are
useful when passing from small matrix exponential charts to conjugation-invariant
neighborhoods.

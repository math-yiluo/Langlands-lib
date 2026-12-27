# Dual conductors in the reflected normalizing factor

This gives a criterion for the local factors in AGIKMS v3, §1.7 and
Theorem 1.8.1, at the bottom intermediate field `ConductorExponent.base F`.
It uses the conductor and Euler conventions in Tate, *Number theoretic
background* (1979), (3.4.5) on p. 15 and (4.1.6) on pp. 20–21.

`dualPresentation` presents the contragredient Weil representation over
the same finite Galois extension. The restriction kernel is closed under
inversion. Surjectivity of inertia restriction therefore identifies the
finite action on the dual with the transpose of the inverse finite action.
`dualPresentation_artin` applies `Ramification.artinConductor_dual` to
the faithful action of finite inertia on the Noetherian valuation ring.
To compare the dimensions of inertia invariants, the proof identifies the
fixed subspaces using the base inclusion and surjectivity, then applies
`Ramification.fixedCodimension_dual` to the whole finite inertia group.

`fullExponent_dual` combines these equalities with equality of the ranks
of the two inertia-fixed monodromy kernels. Indeed, the monodromy correction
is the difference of the invariant and kernel ranks, and the additive
character contributes the same term since the ambient ranks agree.

`ReflectedPair.of_dual` takes continuous underlying Weil actions, an
equivalence of the opposite Weil–Deligne pair with the dual, and bases
giving conjugate Frobenius matrices on the two inertia-fixed monodromy
kernels. The bases and the induced kernel equivalence supply the required
rank equality. The proof chooses a finite presentation, transports the
conditional epsilon values by the given equivalence and applies the
spectral shift formula on both sides. The Euler norm identity follows
from `pairL_reflection`. The equivalence and matrix comparison remain
hypotheses for the pairs occurring in a particular inducing datum.

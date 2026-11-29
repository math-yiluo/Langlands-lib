# Invariant pairings on a finite sum of smooth representations

`MultiplicityFreeInvariantPairingStatement` concerns a finite product of irreducible admissible
complex representations of a group with cofinally many compact open subgroups. When distinct
factors are inequivalent, an invariant bilinear pairing with the product of their smooth duals
is a sum of the factor evaluations multiplied by complex scalars. This is the Schur argument
used for the weak Jacquet modules in Waldspurger's proof of Proposition V.1.1, printed pp. 289–290.

`multiplicityFreeInvariantPairing` restricts the form to two individual factors. Invariance
makes the restricted form an intertwiner to the algebraic dual of the corresponding smooth
contragredient, and `smoothLift` takes it into the smooth bidual. Smooth bidual reflexivity
turns it into an intertwiner between the original factors. Schur's lemma makes it zero for
distinct factors and gives a scalar endomorphism for equal factors. Expanding both vectors
as finite sums of their coordinate insertions gives the formula.

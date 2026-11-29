# Germ expansion in nilpotent orbital distributions

`NilpotentGermExpansionStatement` fixes a finite family of nilpotent orbital distributions
and tests dual to them. For each further Schwartz–Bruhat test, an open neighborhood of
zero in left-regular characteristic coefficients gives a common evaluation formula for
all invariant distributions supported over that neighborhood. The coefficients of the
formula are the values of the invariant distribution on the fixed dual tests.

`nilpotentGermExpansion` derives this assertion from finite-dimensionality and orbital
spanning of the invariant distributions supported on the nilpotent cone. Each nilpotent
orbital distribution belongs to that subspace by compatibility and support of its orbital
measure. A basis can therefore be selected from the nilpotent orbital distributions.
Evaluation from tests onto the dual of the span is surjective because its transpose is
the inclusion of a finite-dimensional subspace of the algebraic dual. Choose a lift of
each basis coordinate functional. Subtracting the corresponding linear combination of
these lifted tests leaves a test annihilated by the nilpotent span. The invariant fiber
vanishing lemma supplies the neighborhood on which the residual test evaluates to zero.

This is the finite-test form of the germ argument of Robert E. Kottwitz, *Harmonic analysis
on reductive p-adic groups and Lie algebras*, Clay Mathematics Proceedings 4 (2005), §17.2,
Theorem 17.1, p. 460. The proof uses the nilpotent spanning assertion associated with
Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups* (notes by
DeBacker and Sally, 1999), §3.2, Lemma 3.3, p. 19. The abstract evaluation formula only
requires the stated spanning and finite-dimensionality hypotheses and applies to any
invariant distribution supported over the chosen coefficient neighborhood.

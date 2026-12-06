# Simple quotients and central characters in finite dimension

`exists_irreducibleLieQuotient` gives a simple quotient of a nonzero
finite-dimensional complex Lie representation. Finite dimensionality gives
the ascending chain condition on submodules for the enveloping algebra.
The quotient by a maximal proper submodule carries the descended Lie
action. The inverse image of any Lie-stable subspace of the quotient is an
enveloping submodule containing the maximal proper submodule.

`lieCentralCharacter` is the algebra homomorphism from the centre of the
enveloping algebra to the complex scalars for a simple finite-dimensional
representation. Its construction is Schur's eigenvalue argument. A
central operator has a nonzero eigenspace over the complex numbers, and
commutation with the Lie action makes that eigenspace invariant.
Injectivity of the scalar action proves the algebra homomorphism laws.
`lift_eq_lieCentralCharacter_smul` gives the scalar action identity.

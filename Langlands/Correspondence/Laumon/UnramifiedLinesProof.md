# Unramified line monodromy

`unramifiedLineMonodromy` proves `UnramifiedLineMonodromyStatement` at the universe of
the finite field. It applies `unramifiedLineMonodromy_of_comparisons` to
`finiteEtaleFieldMonodromy` and `henselianCompletionRamification`.

The finite étale comparison identifies the Galois group of each field with the
automorphism group of its fibre functor. Over the finite field, essential surjectivity
of universal lisse monodromy realizes the scalar action of the character descended
to the residue quotient as the stalk action of a rank-one sheaf. Geometric Frobenius acts by
`unramifiedScalar k ℓ χ`. The character on a Weil element of degree `n` is the
`n`-th power of that scalar.

The completion comparison computes the signed Frobenius action on the end constants
for each Weil element. The reduction uses `fieldMonodromyBaseChange_commutes` to
transfer the scalar action to the pullback stalk at every end. Equality extends to
the whole local Galois group by continuity of the stalk matrix coefficients and
density of the Weil projection.

This is the rank-one realization and pullback of the residue-quotient factorization
from Laumon (1987), (2.1.1), p. 151 and (2.1.5), p. 154, in the setting of
Henniart (1988), §§4.1–4.3, pp. 509–510.

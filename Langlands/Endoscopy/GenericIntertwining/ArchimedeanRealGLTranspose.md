# Inverse transpose for bounded real Hilbert GL parameters

For a real GL block of the Levi in AGIKMS §1.7, `realTranspose` pulls
back the Hilbert action by $g\mapsto(g^{\mathsf T})^{-1}$.
`IsRealHilbertParameter.transpose` identifies a parameter of the
pulled-back irreducible unitary representation, given a bounded parameter
of the original one. Apply `realPositiveDual` to each list entry.
It inverts a real character. For a plane induced from a complex character
$\chi$ it uses $z\mapsto\chi(\bar z)^{-1}$, keeping the positive weight.
Every exponent is negated. Boundedness is preserved and all real parts
remain zero, so the list is still in Langlands order.

## The compact-finite contragredient

The proof of `realTransposeFiniteDual` starts with a nonzero bilinear
transpose pairing $B$ on an irreducible admissible real GL module $V$.
Send $v$ to $B(v,\cdot)$. Inverse transpose fixes orthogonal matrices,
so this map is compact equivariant into the algebraic dual and lands
in its compact-finite part. The pairing identity carries the Lie action
to the dual Lie action composed with the complexification of
$X\mapsto-X^{\mathsf T}$. The kernel is a submodule. The image is a
submodule because the Lie substitution is involutive. Nonvanishing
and irreducibility of the source and the compact-finite dual give a
linear equivalence.

## Applying the two pairings to a standard module

For positive rank, `realTemperedStandardIrreducible` applies to the
standard module since the exponents have equal real part.
`realStandardAdmissible` and `realTransposePairing` give the hypotheses
of the preceding argument. Independently,
`exists_realStandardDualFiniteDualEquiv` identifies the standard module
of the ordinary inverse blocks with the same compact-finite dual. Compose
one equivalence with the inverse of the other.

Inverting the character of a plane reverses the weight sign. Conjugating
its argument again restores the sign. `standardModule_realPositiveDual`
checks the position characters and the absolute Fourier cutoffs
recursively on the blocks. They agree in the two models, so the identity
on functions identifies them and preserves compact translations and real
Lie derivatives. This gives `exists_realTransposeStandardEquiv`.

The differential of inverse transpose follows from its effect on the
matrix exponential. `IsRealHilbertParameter.change` now transports
the original standard intertwiner to a function model for the changed
Hilbert action. In rank zero the list is empty and the group is trivial,
so the identity on the Hilbert space intertwines the two actions.

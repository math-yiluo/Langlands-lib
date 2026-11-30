# The character normalizer acts on the lattice layers

`exists_relativeOrderNormalizer_shift_one` constructs a shift by one on
the lattice chain of a pure stratum on a principal order. Present the
lattices over the spectral integer ring of the normalizing field.
This chain and its one-step translate are principal and have equal
period. An equivalence of the two chains over the field exists by
`LatticeChain.exists_linearEquiv_corresponds_of_isPrincipal`. Its
restriction of scalars gives the required relative normalizer unit.

In `commonCharacter_residueEquiv_on_layers`, powers of the source
shift transport layer zero to layer `i` for each integer `i`. They
normalize the character. Using the normalizer description for the
target, write each power as `y * k` with `y ∈ J¹` and `k` in the target
relative order normalizer. The element `y` has shift zero and acts
trivially on consecutive quotients. Hence `k` has shift `i` and agrees
on the quotient with the source shift power. The source shift commutes
with the source field scalars, and `k` commutes with the target field
scalars. Transporting the scalar equality from layer zero gives the
same residue field comparison on every layer.

This is the normalizer action used to identify the homogeneous residue
factors in Bushnell–Kutzko (1994), (3.4), printed p. 125, and
Bushnell–Kutzko (1993), (5.7.1), printed pp. 195–196.

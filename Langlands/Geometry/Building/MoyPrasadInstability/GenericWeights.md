# Integral conjugation on the generic fibre over affine tests

The generic comparison of the differential in `LieLatticeConjugation` uses
the coefficient test over the fraction field. The same comparison works
over any test algebra of the fraction field. On the dual-number test it
follows by pulling back the integral conjugation action and then using the
generic isomorphisms of the models.

`adjoint_lieMap_of_differential_smul` uses
`AutomorphicAction.differential_baseChange` and naturality of the Lie kernel
under coefficient change. It transports the scalar equation for an
integral Lie vector to the adjoint action on its generic image. This is the
comparison needed to transfer cocharacter weights in the proof of
Kaletha–Prasad, Proposition 13.6.7.

`lieMap_mem_weightSpace` applies the comparison to a cocharacter. Its
base-changed power character takes the original value on the corresponding
test point, which preserves the integer indexing of the weight spaces.

# Finite-level operators on automorphic tensor factors

`AutomorphicTensorFactors.levelFixedTensorMap` realizes the tensor product
of the archimedean factor and the finite level module inside the canonical
automorphic Hilbert space. The finite module uses the inverse scale twist.
That twist is trivial on the compact open level.

`mem_range_levelFixedTensorMap` identifies the level-fixed algebraic
vectors by the fixed-tensor comparison for a smooth finite action.
`levelFixedTensorMap_hecke` applies the pure-tensor integrated-action
identity to the whole tensor product. The Haar measure on the finite
group gives the level volume one, so the resulting operator acts through
the algebraic Hecke action on the finite tensor factor.

`eqOn_levelFixed_of_comp_tensor` extends an equality on these tensors to
the level-fixed Hilbert vectors in a closed adelically invariant summand
using density at the same level. This is the operator comparison used
to separate the finite parts in Kottwitz (1992), proof of Lemma 4.2.

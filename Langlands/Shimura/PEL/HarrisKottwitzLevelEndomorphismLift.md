# Lifting endomorphisms from the finite level module

`harrisSummandLevelOperator` restricts the bounded finite convolution
operator to an invariant automorphic Hilbert summand. The finite Haar
measure used for the endomorphism lift gives the compact open level
volume one.

`AutomorphicTensorFactors.eqOn_summand_of_levelTensor` compares operators
that factor through level averaging. Equality on the pure tensors at
the chosen level gives equality on their tensor span, then on all
level-fixed vectors by density. Averaging gives equality on the summand.
When the algebraic level module is zero, every finite-level Hecke operator
therefore vanishes on the summand.

For a nonzero level module, absolute irreducibility gives surjectivity
from the level Hecke algebra to its endomorphisms. Choose a Hecke
representative for each endomorphism and apply the corresponding bounded
operator. The comparison on pure tensors makes the restriction to the
summand independent of the choice and proves linearity and
multiplicativity. This gives `exists_levelEndomorphismLift`, the
finite algebra action on the summand used to separate traces in
Kottwitz (1992), proof of Lemma 4.2.

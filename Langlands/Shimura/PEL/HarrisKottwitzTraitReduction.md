# Geometric reduction at the Harris place

`traitReduction` composes the map from the prime-local integers to the trait with reduction and the embedding into its geometric residue field. Its spectrum gives the structure morphism of `traitGeometricBase`. On the ring of integers its kernel is the prime of the trait, by the maximal ideal criterion for localization.

`exists_traitReduction` compares this construction with `cmResidueEmbedding` when the prime is `harrisPlace p θ i`. The kernel calculation and `cmResidueEmbedding_eq_zero` give two maps from the same finite residue field. The geometric integers in the algebraic closure of the p-adics are the spectral unit ball. Their residue field is therefore an algebraic closure of the prime field and hence of the common finite field. Extending the second map along the first gives the required comparison. This selects no canonical embedding between the geometric fields.

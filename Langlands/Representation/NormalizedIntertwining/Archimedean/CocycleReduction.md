# Reduction of the archimedean normalized cocycle

The reduction uses three hypotheses. Unnormalized presentations exist for irreducible admissible blocks, normalized composition holds for length-additive products, and the two normalized adjacent-swap operators compose to the identity at common regular parameters.

The proof transports the available block parameters to every permuted tuple and normalizes a presentation for each source and permutation. The intersection of the regular sets for this finite table and the three given presentations is open and dense. At a parameter in that set, the table gives linear maps between the permuted induced modules. The adjacent inverse and length-additive laws give arbitrary composition by the inversion-count induction in `CocyclePermutations`. Composition with the identity compares each given presentation with its table entry. Clearing denominators and applying `cleared_comp_of_nonempty_open` gives the identity at every parameter.

For complex blocks, `complex_normalizedCocycle_of_adjacent_inverse` uses the established length-additive result, so its hypotheses are unnormalized presentation existence and the adjacent inverse law.

For real blocks, `real_normalizedCocycle_of_adjacent_inverse` uses `real_normalized_comp_of_length_additive_of_params_perm` and also assumes that the real Langlands parameters of each irreducible admissible block agree up to permutation.

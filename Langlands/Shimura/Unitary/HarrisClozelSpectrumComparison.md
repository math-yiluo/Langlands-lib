# Selection of a summand by comparing traces

For a fixed `SpectrumTest`, `Isolated` means that the algebra characters away from the exceptional set distinguish one term from all other terms of nonzero coefficient. `TraceComparison` compares a test over a number field with one over the rationals. A choice at each rational prime gives maps from a common test monoid to the upper corners above that prime and the lower corner there. For each family of choices and finite added support, a single nonzero multiplier must relate the two traces for every input.

`exists_eigenvalue_match` assumes this comparison, simultaneous realization of star on the images, separation of tuples of upper algebra characters, and an initial family of choices. Given an isolated upper term of nonzero coefficient, there is a lower term of nonzero coefficient such that, away from a finite set of rational primes, its evaluation equals the product of the upper evaluations for every choice and every input at that prime.

## Origin

The proof applies `exists_matching_summand_cofinite` to upper block characters and lower characters composed with the local maps. `bound_blockCharacter` and `norm_character_le` give a common bound for each input. `blockCharacter_star` and `character_star` give simultaneous conjugation. `SpectrumTest.hasSum_blocks` and `SpectrumTest.hasSum` turn the trace comparison into moment identities. Separation and `eigenvalue_eq_of_blocks` reduce equality of all upper block characters to the isolation hypothesis. Finally `character_eq` converts the selected monoid evaluations to algebra characters on both sides.

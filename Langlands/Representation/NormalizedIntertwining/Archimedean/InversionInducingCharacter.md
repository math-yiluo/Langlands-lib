# Inducing characters and the inversion Jacobian

`inducingCharacter_permuted_eq` identifies the change in the inducing
character when blocks, parameters, and Levi components are permuted
together. The target character at the permuted Levi element equals the
source character times `inversionConjugationFactor`.

The proof writes each character as its parameter-dependent product times
the positive square root of the pairwise block modulus. The
parameter-dependent product is invariant by reindexing. Reordering the
two entries of every upper pair gives a bijection of the source and
target upper pairs. Under this bijection the modulus factors agree on
pairs that preserve their order and are reciprocal on inversions. The
target modulus therefore equals the source modulus times the square of
the product of the inverted target factors. Taking square roots gives
the character identity.

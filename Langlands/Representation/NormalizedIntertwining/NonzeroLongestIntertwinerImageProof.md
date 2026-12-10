# Proof of the image theorem for nonzero intertwiners to the reversed induction

Module `Langlands.Representation.NormalizedIntertwining.NonzeroLongestIntertwinerImageProof`.

The theorem `nonzeroLongestIntertwinerImage` proves
`NonzeroLongestIntertwinerImageStatement`. In positive total rank,
`QuotientImage.isIrreducibleHead_range` uses the grouping of equal real
exponents to transport the map to one from upper to opposite induction
of a common regular Langlands datum. The Jacquet multiplicity argument of
`TemperedOppositeImage.isIrreducible_image` gives irreducibility of the
transported range. Transport back to the original range gives an irreducible
quotient of the source. Its kernel is the kernel of every irreducible
quotient map by uniqueness of the Langlands head.

In total rank zero the inequality `B.length ≤ N` forces the block list to be
empty. The one-dimensional source and the nonzero map give the head via
`QuotientImage.isIrreducibleHead_range_of_length_eq_zero`.

The grouping corresponds to Mœglin–Waldspurger, §I.2 (1), printed p. 609.
The proof uses the representation-theoretic data of the supplied map,
so its conclusion can be applied whenever a separately constructed
normalized value is nonzero. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)

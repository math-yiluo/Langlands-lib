# Singular walls and regular shifts at a compact Cartan

The compact simple root criterion in Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 12.26(b), concerns walls of a chamber. The chamber description in `HarishChandraParameter` and the symmetry of the trace pairing in `CompactCartanCharacterDataProof` give two facts used with that criterion.

For a dominant singular form, either a root orthogonal to the form or its negative is positive. Among the finitely many positive orthogonal roots, choose one of least imaginary value at the regular vector defining the chamber. If it is a sum of two positive roots, additivity of the pairing and dominance imply that both summands are orthogonal. Each has a strictly smaller imaginary value, so the chosen root is simple. Nondegeneracy forces this simple root to be noncompact. When the complexified compact Lie algebra is the whole complexified Lie algebra, every root is compact and the hypotheses of `NondegenerateLimitExistenceStatement` cannot occur.

`IsStrictlyDominant` asks for a positive pairing with every root in the given positive system. If a strictly dominant form is added to a dominant form, the resulting pairing is positive on the given positive roots and negative on their negatives. Every root belongs to one of these two sets, so the sum is regular and its positive system is the given one.

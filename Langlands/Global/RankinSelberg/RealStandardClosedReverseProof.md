# Closed reverse intertwiners for real standard modules: the proof

`realStandardClosedReverse` proves
[`RealStandardClosedReverseStatement`](RealStandardClosedReverse.md) without
hypotheses. For each Langlands-ordered list of real blocks of positive rank it
gives a nonzero \((\mathfrak g,K)\)-intertwiner from the compact-finite vectors
of the real standard module to those of the standard module with the block list
reversed. Its continuous complex-linear extension to the smooth carriers has
closed range and agrees with the intertwiner on compact-finite vectors.

The proof is a single application of two Library theorems.

- `realStandardClosedReverse_of_constituentDominance`, in
  [`RealStandardClosedReverseDominance`](RealStandardClosedReverseDominance.md),
  proves `RealStandardClosedReverseDominanceStatement`. This is the implication
  from `RealLanglandsConstituentDominanceStatement` in universe zero to
  `RealStandardClosedReverseStatement`. It follows the induction on Langlands
  constituents in Casselman's *Canonical extensions of Harish-Chandra modules
  to representations of G* (1989), Theorem 10.4.
- `Langlands.Archimedean.realLanglandsConstituentDominance`, in
  [`RealLanglandsConstituentDominanceProof`](../../Representation/Archimedean/RealLanglandsConstituentDominanceProof.md),
  proves `RealLanglandsConstituentDominanceStatement` at an arbitrary universe
  without hypotheses. An irreducible admissible subquotient of a proper stable
  subspace of an ordered standard module that is the target of a nonzero
  intertwiner from another ordered standard module of the same rank has
  strictly smaller Langlands exponent data.

The theorem instantiates the second result at universe zero and passes it to
the first. Its type is exactly `RealStandardClosedReverseStatement`, with no
universe parameters, and its proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

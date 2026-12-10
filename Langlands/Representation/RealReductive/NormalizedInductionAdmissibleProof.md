# Proof of admissibility of normalized induction from a finite-dimensional representation

`normalizedInductionAdmissible` proves `NormalizedInductionAdmissibleStatement`: for every linear
real reductive group `R` with maximal compact subgroup `K = R.maximalCompact`, every parabolic
pair `P`, every Hilbert representation `σ` of the zero Levi subgroup on a finite-dimensional
space and every complex exponent `ν`, the normalized induced representation
`P.normalizedInductionRep σ ν` is admissible for `K` (`IsAdmissibleLC`).

The proof applies `ParabolicPair.isAdmissibleLC_normalizedInductionRep` of the module
`InductionCompactAdmissibility`, which proves exactly this conclusion under the instance
`FiniteDimensional ℂ σ.Space`; the hypothesis of the statement supplies that instance. The
argument is the compact-picture form of Frobenius reciprocity for `K` (Knapp 1986, §VII.1,
printed p. 169, and Proposition 8.4, printed pp. 207–208; Wallach 1988, 5.2.1–5.2.2, printed
pp. 140–141); see `InductionCompactAdmissibility.md`.

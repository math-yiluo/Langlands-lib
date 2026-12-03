# Descent of σ-discrete series of `GL_n`

The module `Langlands.BaseChange.SigmaDiscreteDescent` proves
`SigmaDiscreteDescentStatement.{u, v, uV, uW}` as `sigmaDiscreteDescent` at all four
universe parameters. Let `E/F` be a cyclic extension of nonarchimedean local fields of
characteristic zero with generator `σ` and degree `l`. Given a σ-discrete series `ρ` of
`GL_n(E)` and `A : SigmaIntertwiner σ n ρ`, the theorem yields an irreducible admissible
square-integrable `π` of `GL_n(F)` and a nonzero `c : ℂ` with
`IsSigmaLift σ l π hπ ρ hρ A c`. Thus the twisted trace of `ρ` for `A` equals `c` times the
trace of `π` for every concordant pair of test functions and every pair of Haar measures.
The fields `F` and `E` lie in `Type u` and `Type v`. The spaces of `π` and `ρ` lie in
`Type uV` and `Type uW`. [Statement](SigmaDiscreteDescentStatement.md)

## Proof

The Lean term applies `sigmaDiscreteDescentFromRegularDescent` to
`sigmaDiscreteRegularDescent` at the same universe parameters.

1. `sigmaDiscreteRegularDescent` supplies `π` and `c` with the trace identity on concordant
   pairs that have σ-regular support on the extension side and regular support with norm
   determinants on the base side. In positive rank, the proof globalizes `ρ` and extracts the
   regular identity from the ordinary and twisted simple trace formulas. The cyclic cuspidal
   fibre theorem identifies the traces of the supplied downstairs cuspidal candidates on
   norm-determinant tests. Local elliptic nonvanishing, together with the genericity and
   unitarizability of the descent, gives square-integrability. In rank zero, the proof
   computes the traces directly.
   [Regular descent](SigmaDiscreteRegularDescent.md)
2. `sigmaDiscreteDescentFromRegularDescent` applies `regularSigmaLiftUpgrade`. This passes
   through the Shintani character identity to obtain `IsSigmaLift` on all concordant pairs,
   using the same `π`, `A` and `c`. [Upgrade from regular descent](SigmaDiscreteDescentReduction.md)

## Sources

- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula* (1989), Chapter 1, Theorem 6.2 (b) (printed p. 51) in the σ-discrete case and §6.3
  (pp. 54–57). The comparison in (6.5) uses the fibre theorem in Chapter 3, Theorem 3.1
  (p. 201). Source `arthur-clozel-1989-base-change`. [Original text](https://www.claymath.org/library/cw/arthur/pdf/30.pdf)
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe pour GLₙ en
  caractéristique non nulle*, Mém. SMF 124 (2011), II.4.6, Théorème (2), existence assertion
  (printed p. 88), with the regular trace comparison and passage to the σ-lift in
  II.6.16–II.6.17 (pp. 131–132), using II.2.9 (pp. 69–71). II.6.1 (p. 118) refers to
  Arthur–Clozel for characteristic zero. Source
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`.
  [Original text](https://www.numdam.org/item/10.24033/msmf.436.pdf)

# The exponent ascent of Bernstein–Lapid, Corollary 6.4

`Langlands.Global.cuspidalExponentAscent` in
`Langlands.Global.AdelicCuspidalExponentAscentProof` proves
`Langlands.Global.CuspidalExponentAscentStatement.{u}` at an arbitrary universe `u`.
The statement ranges over the supplied families of cuspidal projections and unnormalized
exponent decompositions, with closed matrix embeddings of every size.

The proof applies `cuspidalExponentAscent_of_boundedness` from
`Langlands.Global.AdelicCuspidalExponentNonexistenceReduction` to three theorems.

- `cuspidalExponentBoundedness` supplies a bound for each right translate of each constant
  term on the norm-one subgroup of the relative Levi when all nonzero cuspidal exponents are
  along maximal proper parabolics and pair strictly negatively with the coroot of the
  omitted simple root.
- `parabolicCuspidalVanishing` supplies the vanishing criterion from the cuspidal pairings,
  as in Bernstein–Lapid (8.1).
- `constantTermAutomorphy` supplies automorphy of the constant terms on the corresponding
  parabolic quotients.

The reduction uses these inputs to prove the lemma of §6.4 on the relative quotient
`U_R(𝔸) M_R(F) \ G(𝔸)`. It identifies the maximal constant terms with their cuspidal
projections and uses boundedness on a norm-one line to force the corresponding exponential
polynomials to vanish. To apply the relative lemma to the corollary, it takes `R = P ∪ {α}`,
subtracts the cuspidal projection along `R` from the constant term, and uses split-component
differences to retain the exponents with the same real central restriction as `λ`.
This restriction gives the root-span condition in the conclusion. If the surviving
components all have negative coroot pairing, the relative lemma makes the resulting function
zero. Vanishing of its cuspidal projection along `P` and directness of the exponent
decomposition contradict the survival of the nonzero `λ`-component.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*,
  J. Amer. Math. Soc. 37 (2024), §6.4, pp. 203–204, and (8.1), p. 221. The corollary on
  p. 204 is cited as Corollary 6.4 in §6.5. The retained journal PDF is registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`
  (SHA-256 `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`).
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*,
  Cambridge University Press (1995), I.4.1, p. 49, is the growth estimate invoked by
  Bernstein–Lapid for the boundedness step. The retained chapter collection is registered as
  `moeglin-waldspurger-1995-spectral-decomposition`. The file
  `05.4_pp_49_77_Upper_bounds_as_functions_of_the_constant_term.pdf` has
  SHA-256 `a72fe12ffc7707cc35e91375a8fc9dc62c35570afbbb061c0e7ff6db99a90d3d`.

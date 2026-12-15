# The image of the longest normalized intertwining operator

`Langlands.NormalizedIntertwining.langlandsQuotientImage` proves
`LanglandsQuotientImageStatement`, the p-adic assertion of Mœglin–Waldspurger
(1989), §I.2 (1), p. 609.

The proof applies `langlandsQuotientImage_of_temperedHolomorphy` to
`temperedHolomorphy`. The reduction uses square integrability of the blocks
to obtain temperedness. Each inversion of `Fin.revPerm` has indices \(i<j\),
so the weak ordering gives
\(\operatorname{Re}(s_i-s_j) \ge 0\). The tempered theorem therefore gives
holomorphy and nonvanishing of every normalized value, including when some
real parts coincide.

For each such value \(A\), the reduction applies `nonzeroLongestIntertwinerImage`
to the nonzero map into the reversed induction. Its range is an irreducible
head of the original induction. In particular, the quotient onto this range
has the same kernel as every irreducible quotient of the induction.

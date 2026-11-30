# The numerical base case below the ramification index

`Langlands.Henniart.numericalBaseCase` proves
`Langlands.Henniart.NumericalBaseCaseStatement.{uK, uW, uV}`. Under (I1),
(LD), and the existence of numerical injections in ranks at most \(N\),
the refined counts agree and the supercuspidal strata are finite up to
any real slope \(x<e_K\). [Statement](HenniartNumericalBaseCaseStatement.md)

Fix \(n=k+1\le N\) and a Swan exponent \(s\le nx\). Lean multiplies
\(x<e_K\) by the positive rank \(n\), giving \(s<ne_K\), and casts the
inequality back to natural numbers. This is the range in which
`laumonDeligneWeilCount` identifies the extended cardinality of
\(W_K(n,s,f)\) with the polar-part count \(\nu(n,f,s;q_K)\) under (LD).
[Weil-side count](HenniartLaumonDeligneWeilCountProof.md)

The proof takes a numerical injection in rank \(n\) and uses the first
component of `refinedStrata` to bound the count of \(W_K(n,s,f)\) by that
of \(S_K(n,s,f)\). The hypothesis (I1) bounds the latter by
\(\nu(n,f,s;q_K)\). Substituting the Weil-side count gives the reverse
inequality, so antisymmetry gives equality in \(\mathbb{N}_\infty\).
Because the upper bound from (I1) is a natural number,
`Set.finite_of_encard_le_coe` also gives finiteness of \(S_K(n,s,f)\).
[Refined strata proof](HenniartRefinedStrataProof.md)

The comparison follows Proposition `prop:basecase` in §6.2 of *The
numerical local Langlands correspondence for GL_n: counts on the two
sides and the recommended route of proof* (registered source
`operator-numerical-llc-route-2026-11-16`, `numerical-LLC-route.tex`,
lines 1086–1094, SHA-256
`b57ba9428a0d664d0c6beed75bbc2a2d0d73638718a8080c2f913b75acbbb3c8`).

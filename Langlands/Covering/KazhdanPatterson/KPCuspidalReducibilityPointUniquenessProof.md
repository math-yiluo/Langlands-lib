# Uniqueness of a positive reducibility point on a Kazhdan–Patterson cuspidal line

`kpCuspidalReducibilityPointUniqueness` proves
`KPCuspidalReducibilityPointUniquenessStatement` (module
`KPTwoCuspidalProductInputStatements`). Let \(\rho\) be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of
\(\mathrm{GL}_r(F)\), \(r > 0\). Suppose \(s, s' > 0\) and that some
metaplectic tensor products of \((\rho, \rho\nu^s)\) and of
\((\rho, \rho\nu^{s'})\) on the shape \((r, r)\) have reducible normalized
induction. The two realizations may use different comparisons and ambient
central characters. Then \(s = s'\).

## Proof

The proof is the single application
`kpCuspidalReducibilityPointUniqueness_of_integerRatio kpIntegerRatioIrreducibility`.

- `kpCuspidalReducibilityPointUniqueness_of_integerRatio` (module
  `KPPositiveReducibilityPointComparison`) derives the statement from
  `KPIntegerRatioIrreducibilityStatement`. Suppose \(s < s'\) and put
  \(a = s'/s > 1\). Take the positive integer \(k\) with
  \(k < a \le k + 1\). If \(a < k + 1\), `false_of_nonInteger_reducibility_ratio`
  (module `KPComparisonNonIntegerBranch`) shows that \(s\) and \(sa\) are not
  both positive reducibility points. After centering \(\rho\), the irreducible
  socle of the induction of the regular word with exponents
  \(s\cdot(a, k, k - 1, \dots, 0)\) is unitarizable, by the covered Casselman
  criterion. Its Jacquet profiles contradict unitarizability by the opposite
  Jacquet norm obstruction. If \(a = k + 1\), the integer case applies. The
  case \(s' < s\) is symmetric.
- `kpIntegerRatioIrreducibility` (module `KPIntegerRatioIrreducibility`)
  proves `KPIntegerRatioIrreducibilityStatement`: for a positive integer \(k\),
  the numbers \(s\) and \(s(k + 1)\) are not both positive reducibility points
  of \(\rho\). After centering \(\rho\), consider the descending lines
  \(\rho\nu^{sk}, \dots, \rho\nu^{s}\) and \(\rho\nu^{s(k+1)}, \rho\). Their
  socles are unitarizable, and they give a unitarizable metaplectic tensor
  product on the shape \((kr, 2r)\). Its induction embeds in the induction of
  the reordered word with labels \([k, \dots, 1, k + 1, 0]\). The irreducible
  socle of that word (`integerComparisonWordFamily_exists_socle`, module
  `KPIntegerComparisonSocle`) is therefore unitarizable. Its Jacquet profiles
  put label \(k\) first and label \(0\) last. The opposite Jacquet
  obstruction shows that this is impossible for a unitarizable representation.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Representation Theory 27 (2023), §7.1, the paragraph after
Proposition 7.2, printed p. 1082
([journal article](https://doi.org/10.1090/ert/659)). They derive the
uniqueness for Kazhdan–Patterson covers by following Lapid and Mínguez,
*On parabolic induction on inner forms of the general linear group over a
non-archimedean local field*, Selecta Mathematica 22 (2016), Appendix A,
Lemma A.3 and its proof, manuscript pp. 46–47. That proof splits
into the cases \(n < a < n + 1\) and \(a = n + 1\), with
\(n = \lceil a \rceil - 1\). The Lean proof follows the same case split. In
both cases it argues with the covered Casselman criterion and Jacquet profile
norms.

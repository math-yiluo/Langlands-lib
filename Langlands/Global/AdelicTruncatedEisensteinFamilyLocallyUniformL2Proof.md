# Compact-uniform square integrability of truncated holomorphic Eisenstein families

`localTruncatedEisensteinFamilyLocallyUniformL2` proves
`LocalTruncatedEisensteinFamilyLocallyUniformL2Statement` with all of its
hypotheses. For every maximal compact subgroup \(K\) of the statement, every
finite combination \(E\) of standard Eisenstein series that is holomorphic on
a compact set \(C\) of imaginary parameters, and every set of truncation
parameters given in real linear coordinates by a compact set \(U\) on which
all simple roots exceed a threshold chosen before \(U\), the truncations
\(\Lambda^T E(\lambda)\) on the norm-one quotient are square integrable with
one bound for all \(\lambda\in C\) and \(T\in U\).

The proof is the conditional theorem
`localTruncatedEisensteinFamilyLocallyUniformL2_of_continuation` (module
`Langlands.Global.AdelicTruncatedEisensteinFamilyLocallyUniformL2Reduction`)
applied to the Fréchet-valued meromorphic continuation of Eisenstein series,
`EisensteinMeromorphicContinuationStatement.{0}`. That proposition is obtained
from Library theorems in the order of Bernstein and Lapid's argument:

- `eisensteinAnalyticSystem_of_localFiniteness_of_domination` combines the
  local finiteness theorem `uniformGrowthLocalFiniteness` with the domination
  of the system of equations characterizing Eisenstein series,
  `eisensteinSystemDomination`, to give the analytic system of these
  equations;
- `eisensteinMeromorphicContinuation_of_analyticSystem` applies the
  holomorphic part of the principle of meromorphic continuation (Bernstein
  and Lapid, Theorem 3.3),
  `Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic`, to this
  system.

The conditional theorem lifts the finite combination to one weighted Fréchet
space on \(C\), bounds its weighted derivatives on \(G(\mathbb A)^1\)
uniformly at a common compact open level, and then applies the bound of
`exists_normOneTruncationFamilyUniformL2BoundOn`. That bound uses the
estimate of Arthur's Lemma 1.4 in the version
`NormOneFamilyEstimateOnStatement`, with constants common to a root-bounded
set of truncation parameters; Arthur proves the estimate for one fixed
truncation parameter.

Sources: J. Bernstein and E. Lapid, *On the meromorphic continuation of
Eisenstein series*, J. Amer. Math. Soc. 37 (2024), Theorem 2.3(1), p. 191,
Theorem 3.3, p. 194, Theorem 7.2, p. 212, with its proof in §§7.6–7.7,
pp. 219–221, the Proposition of §8.4 and its proof, pp. 223–224, and the
Corollary in §8.6, p. 226; J. Arthur, *A trace formula for reductive groups
II* (1980), Lemma 1.4 and its proof, printed pp. 95–97 (PDF pp. 10–12);
E. Lapid, *On Arthur's asymptotic inner product formula of truncated
Eisenstein series* (2011), §2, Working hypothesis, printed p. 312 (PDF
p. 321), the setting of the statement.

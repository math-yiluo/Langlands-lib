# Continuity in `L²` of truncated holomorphic Eisenstein families: proof

`Langlands.Global.localTruncatedEisensteinFamilyL2Continuity` proves
`LocalTruncatedEisensteinFamilyL2ContinuityStatement` with all of its hypotheses. For every
subgroup \(K\) with the four conditions of the statement, every finite combination
\(E = \sum_l b_l E_P(v_l)\) of standard Eisenstein series that is holomorphic on the imaginary
parameters \(i e(x)\), \(x \in C\), of a compact set \(C\) of real coordinates, there is a
threshold \(c_0\) such that for every truncation parameter \(T\) with \(c_0 < \beta(T)\) for all
simple roots \(\beta\) and every \(x \in C\), the truncation \(\Lambda^T E(i e(x))\) on
\(G(F)\backslash G(\mathbb A)^1\) is square integrable and
\(\|\Lambda^T E(i e(y)) - \Lambda^T E(i e(x))\|_{L^2} \to 0\) as \(y \to x\) within \(C\).

## The conditional theorem

`localTruncatedEisensteinFamilyL2Continuity_of_continuation` derives the proposition from the
Fréchet-valued meromorphic continuation of Eisenstein series,
`EisensteinMeromorphicContinuationStatement.{0}`.

1. *Fréchet lift.* As in `normOneTruncationStandardEisensteinFamilyL2OfContinuation` (module
   `Langlands.Global.AdelicStandardEisensteinTruncationL2Reduction`), the inducing forms are
   transferred to a closed matrix realization of positive size
   (`exists_positiveMatrixEmbedding_of_isClosedSubgroup`), and the smooth dimension is identified
   with the canonical one (`Lie.dimension_eq_of_smoothOfRelativeDimension`), so that the norm-one
   Lie atlas `normOneLieAtlas` applies.
   `exists_compactGrowthLift_standardEisensteinFamily` (module
   `Langlands.Global.AdelicStandardEisensteinCombinationGrowth`) gives a growth exponent \(R\), an
   open level \(L\) and a continuous map \(w\) from \(C\) to the uniform-growth space
   `UniformGrowthFrechetSpace` with exponent \(R\) and level \(L\), whose value at \(x\) is the
   function \(E(i e(x))\) on \(G(\mathbb A)\).
2. *Threshold.* \(c_0\) is the threshold of `exists_normOneTruncation_eLpNorm_le` (module
   `Langlands.Global.ArthurTruncationLinearL2Bound`). It is chosen before \(T\).
3. *Common level.* The set of the values \(w(y)\) and the differences \(w(y) - w(y')\),
   \(y, y' \in C\), is compact, because \(w\) is continuous, \(C\) is compact and subtraction is
   continuous on the space. `compactGrowthFamilyNormOne` gives one compact open level \(K_0\) at
   which all of these functions, restricted to \(G(\mathbb A)^1\), are smooth.
4. *Linear bound.* `exists_normOneTruncation_eLpNorm_le` with \(U = \{T\}\), the level \(K_0\)
   and the exponent \(p = R\) gives a finite set `ops` of norm-one operators and a constant \(A\).
   For each \(X \in\) `ops`, `exists_norm_normOneDifferential_le_weightedDerivative` gives an
   enveloping element \(a_X\) with \(|X f(g)| \le \|W_X f\|\, H(g)^R\) for every \(f\) of the
   space, where \(W_X\) is the continuous linear map `weightedDerivativeCLM` for \(a_X\). Hence
   every \(f\) of the compact set of step 3 satisfies
   \(\|\Lambda^T f\|_{L^2} \le A \sum_{X \in \mathrm{ops}} \|W_X f\|\), and \(\Lambda^T f\) is
   square integrable.
5. *Square integrability.* Step 4 for \(f = w(x)\) gives \(\Lambda^T E(i e(x)) \in L^2\).
6. *Differences.* The functions of the space are continuous and left invariant under \(G(F)\),
   and evaluation is linear in the function. `normOneTruncation_sub` therefore gives
   \(\Lambda^T E(i e(y)) - \Lambda^T E(i e(x)) = \Lambda^T (w(y) - w(x))\) on the quotient, so
   step 4 gives
   \[
     \|\Lambda^T E(i e(y)) - \Lambda^T E(i e(x))\|_{L^2}
       \le A \sum_{X \in \mathrm{ops}} \|W_X(w(y)) - W_X(w(x))\| .
   \]
   The right side is continuous in \(y \in C\), because each \(W_X\) is continuous and linear and
   \(w\) is continuous, and it vanishes at \(y = x\). The squeeze theorem gives the limit along
   the neighbourhood filter of \(x\) in \(C\).

## The unconditional theorem

`localTruncatedEisensteinFamilyL2Continuity` applies the conditional theorem to the term of
`EisensteinMeromorphicContinuationStatement.{0}` built from Library theorems in the order of
Bernstein and Lapid's argument: `eisensteinAnalyticSystem_of_localFiniteness_of_domination`
combines the local finiteness theorem `uniformGrowthLocalFiniteness` with the domination of the
system of equations characterizing Eisenstein series, `eisensteinSystemDomination`, and
`eisensteinMeromorphicContinuation_of_analyticSystem` applies the holomorphic part of the
principle of meromorphic continuation,
`Langlands.Analysis.Meromorphic.meromorphicContinuationHolomorphic`, to this system.

## Sources

- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, `arthur-1980-trace-formula-reductive-groups-II`, Lemma 1.4,
  printed pp. 95–96, and its proof, pp. 96–97 (PDF pp. 10–12).
- J. Arthur, *An introduction to the trace formula* (2005),
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, Proposition 13.2(b), printed p. 71
  (PDF p. 83).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234,
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`, Theorem 2.3(1), p. 191
  (meromorphic continuation into the space of smooth functions of uniform moderate growth), and
  the Corollary at the end of §8.6, p. 226 (near each point, a power series expansion in one
  Fréchet space after multiplication by root factors).
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series* (2011),
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein`, §2, Working hypothesis, printed
  p. 312 (PDF p. 321), and the second limit in the proof of Proposition 1, printed p. 325
  (PDF p. 334).

The argument follows the derivation in the Markdown of
`LocalTruncatedEisensteinFamilyL2ContinuityStatement`. In Lean the Fréchet continuity at one
growth exponent is the continuity of the lift \(w\) into one uniform-growth space, and the passage
from the Siegel set to \(G(\mathbb A)^1\) is built into the weighted derivatives, which are
bounded on all of \(G(\mathbb A)\).

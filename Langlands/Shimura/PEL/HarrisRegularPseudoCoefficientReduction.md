# The regular case of Kottwitz's Lemma 3.1 from one signed pseudo-coefficient

`harrisRegularPseudoCoefficientReduction` proves
`HarrisRegularPseudoCoefficientReductionStatement`: for a finite-dimensional
coefficient `ρ`, the two propositions

- `HarrisTemperedTraceRegularOrbitalStatement` (tempered traces determine the
  orbital integrals at regular semisimple points), and
- `HarrisRegularPseudoCoefficientModelStatement` (every packet member has one
  signed pseudo-coefficient with Kottwitz's stable orbital values at regular
  semisimple points)

together imply `HarrisRegularPseudoCoefficientStableOrbitalStatement` from
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`, the
regular case of Kottwitz's Lemma 3.1 for the Harris similitude group. This file
states the two propositions and does not prove them.

Test functions, representations and their traces, temperedness, packet members,
orbital and stable-class measures, `orbitalTest`, `normalized`,
`stableOrbitalIntegral` and the matrices `pointMatrices` are those of
`Langlands.Shimura.PEL.HarrisKottwitzRealTests`. The covariance condition
`IsCentrallyCovariant` is that of `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`.
`IsRegularSemisimple` and `HasRegularStableOrbitalValues` are those of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`. The
orbital integral is `Langlands.TraceFormula.orbitalIntegral`.

## The two propositions

### Tempered traces determine regular orbital integrals

`HarrisTemperedTraceRegularOrbitalStatement D C` says: for every character
\(\chi\) of the real centre, every Haar measure \(\mu\) on the norm-one section
`normOne σ` and every test function \(f\) covariant under the whole real centre by
\(\chi\), if \(\operatorname{tr}\pi(f) = 0\) for every representation \(\pi\)
(`RealRepresentation`) with central character \(\chi^{-1}\) that is tempered for
\(\mu\), then at every regular semisimple \(\gamma\) and for every choice of
orbital measures `O : OrbitalMeasures D C μ γ c`

\[
  \int_{G_{1,\gamma}\backslash G_1} f\bigl(a_\gamma\, x^{-1}\gamma_1 x\bigr)\,
    d\,O.\mathrm{quotient}(G_{1,\gamma}x) = 0,
\]

the orbital integral
`orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ f.toFun)`. Here
\(\gamma = a_\gamma \gamma_1\) with \(a_\gamma\) a positive real scalar and
\(\gamma_1\) = `normalized σ γ` in the norm-one section, and
\(G_{1,\gamma}\) = `sliceCentralizer D γ` is the centralizer of \(\gamma_1\) in
that section. The integration is over the right cosets \(G_{1,\gamma}x\)
(`orbitalQuotient D γ`, the quotient by \(x \sim hx\) for
\(h \in G_{1,\gamma}\)), on which \(x \mapsto x^{-1}\gamma_1 x\) is well defined,
with the measure `O.quotient`. The trace is the operator trace
of \(\int_{G_1} f(g)\pi(g)\,d\mu(g)\) (`RealRepresentation.HasTrace`).

The proposition does not involve the coefficient or the packet. It is the
principle behind the first step of Kottwitz's proof of Lemma 3.1 (p. 659): to
compute the orbital integral of \(f_\infty\) at a regular point he replaces
\(f_\infty\) by a matrix coefficient of the discrete series representation,
which after scaling has the same tempered traces, and applies a result of
Harish-Chandra. Kottwitz
does not state the principle separately. For real reductive groups it is a
consequence of Harish-Chandra's theory of orbital integrals and tempered
characters. The hypothesis concerns the `RealRepresentation`s of the full real
group, while \(\chi\) is only a group homomorphism. For \(f = 0\) the orbital
integrals vanish directly. For \(f \neq 0\), choose \(g_0\) with
\(f(g_0) \neq 0\); central covariance gives
\(\chi(a) = f(a g_0)/f(g_0)\) for \(a\) in the positive real scalars, so
\(\chi\) is continuous there because \(f\) is smooth. The real group is the
topological product of the positive real scalars and the norm-one section
(`splitCentreContinuousEquiv` in
`Langlands.Shimura.PEL.HarrisKottwitzSplitCentre`), and the positive real scalars
are central. So, for \(f \neq 0\), an irreducible tempered representation of the
section on which its central elements act by \(\chi^{-1}\) extends to a
continuous representation of the full real group by \(\chi^{-1}\) on the
positive real scalars.

### One signed pseudo-coefficient with the regular values

`HarrisRegularPseudoCoefficientModelStatement D C ρ` has the hypotheses of the
target up to the packet member: \(\rho\) irreducible with central character
\(\chi\), \(\mu\) a Haar measure, and \(P_0\) a packet member (`IsPacketMember`).
It asserts that there is a test function \(f_0\), covariant under the whole real
centre by \(\chi\), such that

- \(\operatorname{tr}P(f_0) = (-1)^{n-1}\) if \(P\) is equivalent to \(P_0\) and
  \(0\) otherwise, for every \(P\) with central character \(\chi^{-1}\) that is
  tempered for \(\mu\) (the first clause of `HasSignedPseudoCoefficientTraces`),
  and
- `HasRegularStableOrbitalValues D C ρ μ f₀.toFun`: at every regular semisimple
  point, Kottwitz's stable orbital values for every choice of stable-class
  measures.

The vanishing off the dual infinitesimal character and the integrality of the
traces, the other clauses of `HasSignedPseudoCoefficientTraces`, are not asked
for. `harrisRegularPseudoCoefficientModel_of_regular` proves that the
proposition follows from `HarrisPseudoCoefficientExistenceStatement` and
`HarrisRegularPseudoCoefficientStableOrbitalStatement`: the pseudo-coefficient
given by the first has the regular values by the second. So the proposition asks
for nothing beyond these two.

## Helper

`IsRegularSemisimple.of_isStablyConjugate` proves that a point stably conjugate
to a regular semisimple point is regular semisimple: the placewise characteristic
polynomials agree by `charpoly_eq_of_isStablyConjugate` from
`Langlands.Shimura.PEL.HarrisKottwitzStableInvariants`.

## Proof

`harrisRegularPseudoCoefficientReduction` takes the two propositions and the
hypotheses of the target: an irreducible \(\rho\) with central character
\(\chi\), a Haar measure \(\mu\), a packet member \(P_0\) and a centrally
covariant \(f\) with `HasSignedPseudoCoefficientTraces D C ρ μ P₀ f`.

1. The model proposition gives \(f_0\) with the signed delta traces on tempered
   representations and the regular stable orbital values.
2. Let \(g = f - f_0\), the test function
   `TestFunction.linearCombination ![1, -1] ![f, f₀]` from
   `Langlands.Shimura.PEL.HarrisEulerPoincareTraceReduction`. It is centrally
   covariant by `isCentrallyCovariant_linearCombination`. For every tempered
   \(P\) with central character \(\chi^{-1}\), \(f\) and \(f_0\) have the same
   trace \(c_P\) (\((-1)^{n-1}\) or \(0\)), so
   `RealRepresentation.hasTrace_linearCombination` gives
   \(\operatorname{tr}P(g) = 1\cdot c_P + (-1)\cdot c_P = 0\).
3. Let \(\gamma\) be regular semisimple and `M` stable-class measures at
   \(\gamma\). Every representative `M.representatives i` is stably conjugate to
   \(\gamma\) (`M.inStableClass i`), hence regular semisimple by the helper. The
   tempered-trace proposition, applied to \(g\) at this representative with the
   orbital measures `M.orbital i`, gives a vanishing orbital integral of \(g\).
4. On each coset the orbit function of \(g\) is the orbit function of \(f\) minus
   that of \(f_0\). Both are integrable for the quotient measure by
   `integrable_orbitalTest_of_isSemisimple` from
   `Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits`, since the representative
   is semisimple (`M.semisimple i`). Linearity of the integral
   (`MeasureTheory.integral_sub`) then shows that \(f\) and \(f_0\) have the same
   orbital integral at each representative, and so the same
   `stableOrbitalIntegral D C M`.
5. The regular stable orbital values of \(f_0\) at \(\gamma\) and `M` are
   therefore those of \(f\).

The target and both propositions fix the instance `Module.Finite ℚ A` by
`D.finite_rat`, and the proof fixes the same instance. The conditional
`(-1)^(n-1)` or `0` is decided classically, as in
`HasSignedPseudoCoefficientTraces`.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Lemma 3.1 and the first step of its
  proof, the replacement of \(f_\infty\) by a matrix coefficient at regular
  points, are on printed p. 659 (PDF p. 7).
  [Original article](https://doi.org/10.1007/BF02100620)

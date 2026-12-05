# Signed pseudo-coefficients from the Clozel–Delorme input

The module `Langlands.Shimura.PEL.HarrisPseudoCoefficientExistenceReduction`
derives the existence of centrally covariant signed pseudo-coefficients for the
Harris similitude group, `HarrisPseudoCoefficientExistenceStatement` of
`Langlands.Shimura.PEL.HarrisKottwitzRealInputs`, from the two propositions of
`Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`.

## Statement

`HarrisPseudoCoefficientExistenceReductionStatement D C ρ`, for a
finite-dimensional coefficient `ρ`, is the implication
\[
\texttt{HarrisDiscreteSeriesPseudoCoefficientStatement}\ D\ C
\ \to\ \texttt{HarrisIntegralTraceExtensionStatement}\ D\ C\ \rho
\ \to\ \texttt{HarrisPseudoCoefficientExistenceStatement}\ D\ C\ \rho .
\]
All five universe levels `u v w a h` are free, and the representations in the
three propositions live in the same universe `h`. The first premise gives a
`K_∞`-finite pseudo-coefficient of each essentially discrete-series
representation on the tempered representations with the same central
character (Clozel–Delorme, Proposition 1.1). The second carries integral traces
supported at the dual infinitesimal character from the tempered
representations to all irreducible admissible representations with central
character \(\chi^{-1}\) (Kottwitz, printed p. 657). The Markdown page of
`HarrisPseudoCoefficientInputs` describes both and their sources.

## Proof

`harrisPseudoCoefficientExistenceReduction` proves the statement. Let `ρ` be
irreducible with central character \(\chi\), let \(\mu\) be a Haar measure on the
norm-one group \(G_1\), and let \(\pi_0\) be a packet member (`IsPacketMember`):
an essentially discrete-series representation with central character
\(\chi^{-1}\) and the infinitesimal character of the contragredient coefficient
\(\xi^\vee\).

1. *Pseudo-coefficient.* The first premise, applied to \(\chi\), \(\mu\) and
   \(\pi_0\), gives a `K_∞`-finite `TestFunction σ χ` \(f\) with trace \(1\) on
   \(\pi_0\) and \(0\) on every inequivalent tempered representation with
   central character \(\chi^{-1}\).
2. *Sign.* Let \(s=(-1)^{n-1}\) and \(f_1=sf\), the test function
   `scaledTestFunction s f`. It is smooth by `IsSmoothReal.const_smul`,
   compactly supported on \(G_1\) and covariant under the positive real scalars
   \(A^+\).
   It is `K_∞`-finite by `IsFiniteVector.smul`.
   `RealRepresentation.HasTrace.const_smul` shows that a trace \(c\) of \(f\)
   becomes the trace \(sc\) of \(sf\). The integrated operator is multiplied by
   \(s\) and stays trace class (`isTraceClass_smul`); its trace is multiplied
   by \(s\) (`operatorTrace_smul`), and so is the integral (`integral_smul`).
   So \(f_1\) has trace \(s\) on \(\pi_0\) and \(0\) on the other tempered
   representations with central character \(\chi^{-1}\).
3. *Tempered integrality.* Let \(\pi\) be tempered with central character
   \(\chi^{-1}\). If \(\pi\) is equivalent to \(\pi_0\), it has the dual
   infinitesimal character because \(\pi_0\) has
   (`IsEquivalent.hasDualInfinitesimalCharacter_iff`). Its trace \(s\) is the
   integer \((-1)^{n-1}\). Otherwise the trace is \(0\). In both cases
   `HasIntegralDualTraces` holds for \(f_1\) and \(\pi\).
4. *Extension.* The second premise, applied to \(f_1\), gives
   `HasIntegralDualTraces` for \(f_1\) on every representation with central
   character \(\chi^{-1}\).
5. *Central averaging.* The coefficient character \(\chi\) is continuous
   (`continuous_coefficientCharacter`). `exists_centrallyCovariant_average` from
   `Langlands.Shimura.PEL.HarrisCentralAverage` gives a `TestFunction σ χ` \(f'\)
   with `IsCentrallyCovariant D f'`. For every Haar measure on \(G_1\) and
   every representation with central character \(\chi^{-1}\), \(f'\) has exactly
   the traces of \(f_1\). The traces of steps 2 and 4 therefore hold for \(f'\).
   These are the two parts of `HasSignedPseudoCoefficientTraces D C ρ μ π₀ f'`.

The extension premise is applied to the `K_∞`-finite function \(f_1\) before
averaging. Averaging over the compact centre changes no trace on the
representations with central character \(\chi^{-1}\), so the proof does not
need finiteness of \(f'\) under \(K_\infty\). That finiteness does hold, because
averaging is linear and commutes with left translations (see the page of
`HarrisCentralAverage`), but neither module proves it.

## Sources

- R. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), 653–665,
  `kottwitz-1992-lambda-adic-simple-shimura`. Printed p. 657 (PDF p. 5): the
  function \(f_\infty\) is \((-1)^{\dim S_K}\) times a pseudo-coefficient of
  \(\pi^0_\infty\), with \(\dim S_K=n-1\), and its traces vanish outside
  \(\Pi_\infty\) and are integers on \(\Pi_\infty\).
  [Original article](https://doi.org/10.1007/BF02100620)
- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes
  réductifs réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
  `clozel-delorme-1985-pseudo-coefficients`. Proposition 1.1, printed p. 385:
  pseudo-coefficients of discrete-series representations. The closing remark,
  printed p. 387, extends part (ii) of Théorème 1.2 (Euler–Poincaré functions)
  to a group with noncompact full centre \(C\) and a fixed central character,
  with functions compactly supported modulo \(C\) and transforming under \(C\)
  by the inverse character. Here the covariance under the full centre
  \(Z(\mathbb R)\) comes instead from the derived averaging over \(Z_1\) in
  `HarrisCentralAverage`.
  [Original article](https://www.i2m.univ-amu.fr/perso/patrick.delorme/reprints-delorme/1985PseudocoeffCRAsSClozel.pdf)

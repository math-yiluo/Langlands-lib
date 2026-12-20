# Proof of the evaluation of the intertwined tensor section

`Langlands.Endoscopy.SU21.testEvaluation` proves
[TestEvaluationStatement](TestEvaluation.md). Let $E/F$ be a quadratic
extension of finite extensions of $\mathbf Q_p$ with the module topology.
Take self-dual measures $dx$ on $F$ for $\psi$, $dz$ on $E$ for
$\psi_E=\psi\circ\operatorname{Tr}_{E/F}$ and $dy$ on the trace-zero line
$E_0$ for $\psi\circ\beta$. Take unitary characters $\chi$ of $E^\times$ and
$\mu$ of $E^1$, and $0<\Re s<1/2$. Write $\kappa=\chi\widetilde\mu^{-1}$
(`inducingChar χ μ`), $\chi_0=\chi|_{F^\times}$ and $\rho(x)=\chi(x\bar x)$
(`normLift F χ`). Let $f$ be the section with open-cell values
$\varphi(b)h(c)$, where $\widehat\varphi$ has compact support disjoint from
zero. The theorem proves that the Whittaker integral of $Jf$ converges and
$$
\Omega(Jf)=\frac{\gamma_F(2s,\chi_0,\psi)}
 {\gamma_E(s,\kappa,\psi_E)\,\gamma_E(2s,\rho,\psi_E)}\,\Omega(f).
$$

This is the computation of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, proof of Proposition 2.7.4, §2.7, printed
pp. 61–62 (`agikms-2410-13504-v3-pdf`; in `2410.13504.tex` of
`agikms-2410-13504-v3`, lines 4376–4418). The proof stops before the
relation between the λ-factor and the gamma factors. Every integral in the
Lean proof converges absolutely on the strip, and no analytic continuation
is used.

## Inputs

The proof uses the following theorems of the Library.

- `centralAverage` proves [CentralAverageStatement](CentralAverage.md). It
  is applied with the measure $dz$ on $E$. For each $b\in E$, the function
  $c\mapsto Jf(w^{-1}n(b,c))$ is integrable on $E_0$, and
  $$\int_{E_0}Jf(w^{-1}n(b,c))\,dc
   =\chi(2)^{-1}|2|_E^{1/2-s}\Bigl(\int_{E_0}h\Bigr)A(s,\kappa)\,
    Z(2s,\rho,\varphi_b).$$
  Here $\varphi_b(x)=\varphi(x+b)$ (`TateRecovery.translate`), $A$ is
  `lineIntegral dy`, and $Z$ is the Tate integral over $E^\times$ against
  `TateRecovery.multiplicativeMeasure dz`.
- `TateRecovery.tateStrip` proves the functional equation
  [TateStripStatement](../TateStrip.md) on the unitary strip. It is applied
  on $E$ twice. For $\rho$ at $2s$ it gives $\gamma_E(2s,\rho,\psi_E)\neq0$
  and
  $$Z(1-2s,\rho^{-1},\widehat{\varphi_b})=\gamma_E(2s,\rho,\psi_E)\,
   Z(2s,\rho,\varphi_b).$$
  For $\kappa$ at $s$ it gives $\gamma_E(s,\kappa,\psi_E)\neq0$.
  `TateRecovery.translation` shows that $\varphi_b$ is a Schwartz–Bruhat
  function. `TateRecovery.padicZeta` identifies the additive form
  `PadicAbelian.zeta` of the functional equation with the integrals over
  $E^\times$. Hence `TateRecovery.translatedZeta` at $b$ equals
  $\gamma_E(2s,\rho,\psi_E)\,Z(2s,\rho,\varphi_b)$ (step `hZ`).
- `TateRecovery.recovery` proves Lemma 2.7.1
  ([RecoveryStatement](../TateRecoveryStatement.md)). It is applied with
  $a=-1$, the character $\rho$ and the parameter $2s$. The function
  $b\mapsto Z(1-2s,\rho^{-1},\widehat{\varphi_b})\psi_E(-b)$ is integrable on
  $E$, and its integral is $\widehat\varphi(-1)\rho(-1)^{-1}|-1|_E^{-2s}$.
- `traceIdentity` proves Lemma 2.7.2
  ([TraceIdentityStatement](TraceIdentity.md)). It is applied to $\kappa$,
  which is unitary. Since $\gamma_E(s,\kappa,\psi_E)\neq0$, it gives
  $$A(s,\kappa)=\kappa(2)|2|_E^{s-1/2}\,
   \frac{\gamma_F(2s,\kappa_0,\psi)}{\gamma_E(s,\kappa,\psi_E)}.$$
- `testSection` proves [TestSectionStatement](TestSection.md). It gives
  $\Omega(f)=\widehat\varphi(-1)\widehat h(0)$. The character
  `ψ.tracePullback` of that statement equals `TF.traceCharacter TE ψ` by
  definition. Since $\beta(t,0)=0$, one has $\widehat h(0)=\int_{E_0}h$
  (`lineFourier_zero`).

## Character identities

The section `Characters` of the module proves these identities.

- $\kappa$ and $\rho$ are unitary (`inducingChar_unitary`,
  `normLift_unitary`).
- For $a\in F^\times$ one has $a/\bar a=1$ (`ratio_algebraMap`). So
  $\widetilde\mu$ is trivial on $F^\times$. Hence $\kappa_0=\chi_0$
  (`restrictChar_inducingChar`) and $\kappa(2)=\chi(2)$
  (`inducingChar_two`). In particular the gamma factor over $F$ in
  `traceIdentity` is the one of the statement.
- $\rho(-1)=\chi\bigl((-1)\overline{(-1)}\bigr)=\chi(1)=1$
  (`normLift_neg_one`), and $|-1|_E^{t}=1$ (`absPower_neg_one`).
- $|2|_E^{1/2-s}\,|2|_E^{s-1/2}=1$ (`absPower_two_cancel`).

## Assembly

Put
$$C=\chi(2)^{-1}|2|_E^{1/2-s}\Bigl(\int_{E_0}h\Bigr)A(s,\kappa)\,
 \gamma_E(2s,\rho,\psi_E)^{-1}.$$
By the central average and step `hZ`, for every $b$ (`hinner`)
$$\int_{E_0}Jf(w^{-1}n(b,c))\,\psi_E(-b)\,dc
 =C\,Z(1-2s,\rho^{-1},\widehat{\varphi_b})\,\psi_E(-b).$$
This proves the integrability in `WhittakerIntegrable`. The inner functions
are integrable by the central average. The outer function is $C$ times the
integrable function of the recovery lemma. Integrating over $b$ and using
the recovery lemma gives $\Omega(Jf)=C\,\widehat\varphi(-1)$, because
$\rho(-1)=1$ and $|-1|_E=1$.

It remains to substitute $A(s,\kappa)$ from `traceIdentity` and
$\Omega(f)=\widehat\varphi(-1)\int_{E_0}h$. The factors $\chi(2)^{-1}$ and
$\chi(2)$ cancel, and so do the two powers of $|2|_E$. `final_algebra`
records this computation in $\mathbf C$. The result is the asserted ratio
of three gamma factors.

## The dual character

The intermediate displays on pp. 61–62 of the source write
$Z(1-2s,\widetilde\chi_0,\widehat{\varphi_b})$ without the inverse. The Lean
proof uses $\rho^{-1}$, as in (FE) on p. 56. This is the character in
`TateRecovery.translatedZeta` and in Lemma 2.7.1.

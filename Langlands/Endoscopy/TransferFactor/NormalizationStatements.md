# The variants Δ_D and Δ′ in terms of the Langlands–Shelstad terms (statements)

Module `Langlands.Endoscopy.TransferFactor.NormalizationStatements`.

For the Weil-domain comparisons, see [WeilNormalizationStatements](WeilNormalizationStatements.md).
The propositions here use the unsatisfiable fixed-data predicate of `RelativeStatements`;
see the scope discussion in [WeilRelativeStatements](WeilRelativeStatements.md).
The definitions of the five terms of the factor do not use that predicate.

The setting is standard endoscopy for a quasi-split group $G$ over a nonarchimedean local field
$F$. The module states how the two variants of Kottwitz–Shelstad 2012 are expressed through the
five terms of the Langlands–Shelstad factor
$\Delta_0=\Delta_I\Delta_{II}\Delta_{III_1}\Delta_{III_2}\Delta_{IV}$ of the datum $(H,s,\xi)$.
The two variants are $\Delta_{D,0}$ and $\Delta'_0$, both defined in
`Langlands.Endoscopy.TransferFactor.Whittaker`.

Sources:

- R. Kottwitz and D. Shelstad, *On splitting invariants and sign conventions in endoscopic
  transfer*, arXiv:1201.5658:
  - §5.1, (5.1.1)–(5.1.2): $\Delta_{III_2}=\langle\gamma,a(\chi)\rangle$ and
    $\Delta_{III_2,D}=\langle\gamma,a(\chi^{-1})\rangle^{-1}$.
  - §5.5 (pp. 15–16): $\Delta'_0$, which in standard endoscopy is $\Delta_0$ for
    $(H,s^{-1},\xi)$.
- R. P. Langlands and D. Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987):
  - Lemmas 3.3.D and 3.5.A: how $\Delta_{II}$ and $\Delta_{III_2}$ change with the χ-data.
  - (3.2) and (3.4): $\Delta_I$ and $\Delta_{III_1}$ are pairings with $s_T$.

The module proves nothing.

## Definitions

`choiceDeltaI a₀ dsc c`, `choiceDeltaII c`, `choiceDeltaIIIOne a₀ γG c`,
`choiceDeltaIIITwo D q pair s₀ sH c` and `choiceDeltaIV v c` are the five factors of
`deltaZero` (from `Langlands.Endoscopy.TransferFactor.Relative`), each as a complex number, for
the choices `c`. Their product is `deltaZero D q a₀ dsc pair s₀ sH v γG c`.

## Statements

All three statements quantify over the data of
`Langlands.Endoscopy.TransferFactor.RelativeStatements` and assume `IsQuasiSplitTransferData`.
In each, $\gamma_G$ is strongly regular and the choices are admissible (`IsQuasiSplitChoice`).

- `DeltaIIITwoDComparisonStatement`. Suppose that the choices `c` and `c.invChi` (the χ-data
  inverted) are both admissible for $(\gamma_H,\gamma_G)$. Then
  $$\Delta_{II}\,\Delta_{III_2,D}\cdot\Delta_{II}\,\Delta_{III_2}=1 .$$
  Since the other three terms of $\Delta_{D,0}$ and $\Delta_0$ agree, this gives
  $\Delta_{D,0}=\Delta_I\Delta_{II}^{-1}\Delta_{III_1}\Delta_{III_2}^{-1}\Delta_{IV}$.

  The expected argument runs as follows. Replacing χ by $\chi^{-1}$ inverts $\Delta_{II}$. The
  product $\Delta_{II}\Delta_{III_2}$ does not depend on the χ-data: that is LS Lemmas 3.3.D
  and 3.5.A, and it follows from `DeltaZeroIndependenceStatement` because $\Delta_I$,
  $\Delta_{III_1}$ and $\Delta_{IV}$ do not involve χ. Hence
  $\langle\gamma,a(\chi^{-1})\rangle=\Delta_{II}^2\langle\gamma,a(\chi)\rangle$.
- `DeltaZeroInverseDatumStatement`. Let `D'` be the datum $(H,s^{-1},\xi)$ (`IsInverseDatum D D'`),
  with the same fixed data. For admissible choices `c` for `D` and `c'` for `D'`,
  $$\Delta_0^{D'}(c')=\Delta_I^{-1}\,\Delta_{II}\,\Delta_{III_1}^{-1}\,\Delta_{III_2}\,
  \Delta_{IV},$$
  the terms on the right taken for `D` at `c`. The datum enters $\Delta_I$ and $\Delta_{III_1}$
  only through $s_T$, which changes to $s_T^{-1}$. It enters $\Delta_{III_2}$ only through
  $\mathcal H$, which is the same for both data.
- `DeltaZeroDPrimeProductStatement`. With `D'` as above and `c`, `c.invChi`, `c'` admissible,
  $\Delta_{D,0}(c)\,\Delta_0^{D'}(c')=\Delta_{IV}(c)^2$. This combines the two statements above.

## Comparison with the formulas of Kottwitz–Shelstad 2012

KS write $\Delta^\lambda_D=\varepsilon_L(V,\psi)\Delta^{new}_I\Delta_{II}^{-1}\Delta_{III}\Delta_{IV}$
(second line of (5.5.1)) and
$\Delta'_0=(\Delta^{new}_I\Delta_{III})^{-1}\Delta_{II}\Delta_{IV}$ (§5.5). Here $\Delta_{III}$ and
$\Delta^{new}_I$ are their twisted terms. The module does not identify those terms with the
Langlands–Shelstad terms in standard endoscopy. If $\Delta^{new}_I=\Delta_I$ and
$\Delta_{III}=\Delta_{III_1}\Delta_{III_2}^{-1}$, the first two statements reduce to these two
formulas.

## Scope

- Nonarchimedean $F$, quasi-split $G$, and the case where $\mathcal H$ is an L-group of $H$.
- The Whittaker normalized factors differ from $\Delta_{D,0}$ and $\Delta'_0$ by the common factor
  $\varepsilon$ (`IsWhittakerNormalizedD`, `IsWhittakerNormalizedPrime`). No statement about
  $\varepsilon_L(V,\psi)$ itself is made, since it is an input.
- The statements do not assert that admissible choices exist.

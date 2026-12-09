# The singular orbital identity at the split charts for self-dual centralizer measures

Part 4 of the passage to all semisimple elements at the split charts
(`SplitChartSingularOrbitalIdentityStatement`, in `KottwitzSplitChartSingularParts`) normalizes
the centralizer Haar measures by one tangent volume `V` (`CentralizerTangentVolume`,
`AssociatedOrdinaryHaar`, `AssociatedTwistedHaar`). This module states the same identity for
centralizer measures normalized by self-dual measures of trace forms, and shows that this
version implies Part 4. It does not prove the self-dual version.

## Definitions

Let `h : IsSplitAbovePrime E K p`, `D` a test datum with unramified extension `L` of `ℚ_p`, and
`ψ` a nontrivial continuous unitary additive character of `ℚ_p`. Write `C_x` for the centralizer
algebra of `x ∈ G(ℚ_p)` (`chartCentralizerAlgebra`) and `C'_δ` for the twisted centralizer
algebra of `δ ∈ G(L)` (`twistedChartCentralizerAlgebra`), with their trace forms
`chartCentralizerTraceForm` and `twistedChartCentralizerTraceForm`
(`KottwitzSplitCentralizerHaarComparison`).

- `SelfDualCentralizerMeasures h ψ mx md`: there is `l` with
  `mx.map (chartCentralizerEquiv c h x) = l • unitHaarOfAdditive C_x (pairingSelfDualMeasure ψ B_x)`
  and
  `md.map (twistedChartCentralizerEquiv D h δ) = l • unitHaarOfAdditive C'_δ (pairingSelfDualMeasure ψ B'_δ)`.
  The algebras and their unit groups carry their Borel σ-algebras.
- `SelfDualSingularOrbitalIdentityAt h B γ`: the statement `SingularOrbitalIdentityAt B γ`, with
  the hypotheses `V.AssociatedOrdinaryHaar x mx` and `V.AssociatedTwistedHaar D δ md` replaced
  by a character `ψ` and `SelfDualCentralizerMeasures h ψ mx md`. All other hypotheses
  (stable conjugacy, norms, ambient Haar measures with level volume one, right invariant
  centralizer Haar measures, compatible quotient measures, integrability, centralizer models)
  and the conclusion
  `O_x(f_j) = (-1)^{r_x - r_δ} TO_δ(φ_j)` are the same.
- `SplitChartSelfDualSingularOrbitalIdentityStatement`: at every split chart, with the regular
  stable matching hypothesis of Part 4, `SelfDualSingularOrbitalIdentityAt` holds at every
  semisimple `γ`.
- `baseFieldCharacter p`: the standard character of `ℚ_p`, the restriction of the standard
  character of the adeles of `ℚ` (`HeckeFunctionalEquation.finiteAdditiveRestriction`,
  `HeckeFunctionalEquation.standardGlobalAdditiveCharacter`).

## Results

- `singularOrbitalIdentityAt_of_selfDual`: at a semisimple `γ`,
  `SelfDualSingularOrbitalIdentityAt h B γ` implies `SingularOrbitalIdentityAt B γ`. Given the
  data of the latter, the matrix coordinates of `x` at the upper places are semisimple
  (`isSemisimple_chart_of_isStablyConjugate`), so the trace form on `C_x` is nondegenerate
  (`chartCentralizerTraceForm_nondegenerate`). Then
  `exists_map_centralizerEquivs_eq_smul_selfDual`, applied with `ψ = baseFieldCharacter p`, shows
  that measures normalized by one tangent volume satisfy `SelfDualCentralizerMeasures`.
- `splitChartSingularOrbitalIdentity_of_selfDual`:
  `SplitChartSelfDualSingularOrbitalIdentityStatement` implies
  `SplitChartSingularOrbitalIdentityStatement`.

## Origin

Normalizing the measures on the centralizer of `x` and on the twisted centralizer of `δ`
compatibly through the inner twist between them is the measure convention of the comparison of
orbital and twisted orbital integrals in base change (Arthur–Clozel, *Simple Algebras, Base
Change, and the Advanced Theory of the Trace Formula* (1989), Chapter 1). Self-dual measures of
trace forms make this convention explicit on both centralizer algebras. The Library's
tangent-volume normalization agrees with it up to one common scalar.

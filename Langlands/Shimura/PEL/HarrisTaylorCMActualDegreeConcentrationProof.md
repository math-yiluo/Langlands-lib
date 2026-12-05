# Degree concentration on the actual archimedean similitude pair: proof

`cmHarrisActualDegreeConcentration` proves `CMHarrisActualDegreeConcentrationStatement`
(module `Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationStatement`): for a
central simple unitary datum `D` of degree `n` with Harris charts `C`, under the rank
alternative, an irreducible admissible `(𝔤, K_∞)`-module of `D.archimedeanPair C` that is
essentially unitarizable in the matrix chart has nonzero relative cohomology against an
absolutely irreducible algebraic coefficient of regular highest weight only in degree
`n - 1`.

The proof moves everything to the matrix pair `harrisPair n (E →+* ℝ) C.distinguished`
along the chart isomorphisms `D.archimedeanCentralizerChartEquiv C : K_∞ ≃* harrisKInfinity`
and `D.complexLieChartEquiv C : 𝔤 ≃ₗ⁅ℂ⁆ HarrisLieAlgebra`, and there combines two results of
the Library: `cmHarrisMatsushimaRealReduction` (reduction to `SU(n - 1, 1)`) and
`specialUnitaryRegularVanishing` (vanishing outside degree `p (n - p)`).

## Curves and topology in the chart

* `isHarrisTangent_realSimilitudesEquiv_pointsExp`: for `X` in the real Lie algebra of `GG`,
  the chart image `t ↦ C.realSimilitudesEquiv (D.pointsExp C (t X))` of the exponential curve
  is a Harris tangent curve (`IsHarrisTangent`) with tangent vector the chart image of
  `1 ⊗ X`. The multiplier coordinate is `exp(t ν(X))`; the matrix coordinates are the
  entries of `exp(t · e(X))` for the chart `e = D.realMatrixEquiv C`
  (`CentralSimpleUnitaryData.realMatrixEquiv_realExp`), differentiated with
  `hasDerivAt_exp_smul_const'`.
* `archimedeanPair_isTangent_iff`: the tangent relation of `D.archimedeanPair C` is
  `D.archimedeanTangent C`.
* `archimedeanTangent_chartEquiv_symm`: a tangent curve `γ` of `harrisPair` with tangent
  vector `x` pulls back to a tangent curve of `D.archimedeanPair C` with tangent vector
  `(D.complexLieChartEquiv C).symm x`. The compatibility of `harrisPair`
  (`harrisPair_isCompatible`) gives `γ 0 = 1` and that `x` lies in the real form;
  `complexLieChartEquiv_image_realForm` writes `x` as the chart image of `1 ⊗ X`; the
  derivative of `ℓ(γ(t))` for a real functional `ℓ` on `ℝ ⊗_ℚ A` is the derivative of the
  matrix coordinates of `γ` followed by the linear map `ℓ ∘ e⁻¹`.
* `continuous_archimedeanCentralizerChartEquiv` and its inverse: the chart is a
  homeomorphism, from `D.realChartHomeomorph C` and the subspace topologies.

## Transport of `(𝔤, K_∞)`-modules

For a `(𝔤, K_∞)`-module `(ρ_∞, π_∞)` of `D.archimedeanPair C`, the precompositions with the
inverse charts form a module of `harrisPair` (`isGKModule_chart`): `K_∞`-finiteness because
the orbit spans agree (the chart is surjective), continuity of matrix coefficients by
continuity of the inverse chart, the tangent condition by `archimedeanTangent_chartEquiv_symm`,
and covariance by `D.complexLieChartEquiv_archimedeanAdjoint C`. Irreducibility
(`isIrreducibleGKModule_chart`) and admissibility (`isAdmissibleGKModule_chart`, using that
`τ ↦ τ ∘ chart` preserves continuity) are transported in the same way.

`archimedeanPairChartHom` and `archimedeanPairChartInv` are the chart and its inverse as maps
of pairs (`HarishChandraPair.RelativePairHom`): the chart maps the complexified centralizer
algebra `D.complexArchimedeanCentralizerLie C` onto the subalgebra `kAlgebra` of `harrisPair`
(`complexLieChartEquiv_map_centralizer`) and intertwines the adjoint actions
(`complexLieChartEquiv_archimedeanAdjoint`).

## The coefficient system

* `cmHarrisRealCoefficientRep_realSimilitudesEquiv`: the matrix-chart coefficient
  representation `cmHarrisRealCoefficientRep D C ρ` at the chart image of `g ∈ GG(ℝ)` is
  `D.coefficientRepresentation ρ g` (both are `ρ` on the image of `g` in the `ℂ`-points of
  the base change, by `baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints`).
* `coefficientLie_eq_of_isHarrisDifferential`: if `ξ` is a Harris differential of
  `cmHarrisRealCoefficientRep D C ρ` (`IsHarrisDifferential`), then
  `D.coefficientLie ρ x = ξ (D.complexLieChartEquiv C x)`. Both sides are `ℂ`-linear, so it
  suffices to take `x = 1 ⊗ X`; then, for every vector `w` and every linear functional `ℓ`,
  both `ℓ(D.coefficientLie ρ (1 ⊗ X) w)` (by
  `hasDerivAt_pair_coefficientRepresentation_pointsExp`) and `ℓ(ξ(chart(1 ⊗ X)) w)` (by the
  Harris differential property along the tangent curve of the first bullet above) are the
  derivative at `0` of `t ↦ ℓ(ρ(exp(tX)) w)`, and derivatives are unique.
* `tensorCohomologyChartEquiv`: for such `ξ`, the relative cohomology
  `H^i(𝔤, K_∞; V ⊗_ℂ (ℂ ⊗_K W))` of `D.archimedeanPair C`, where `V` carries
  `(ρ_∞, π_∞)` and the coefficient module `ℂ ⊗_K W` carries the actual actions
  `D.coefficientKRepresentation C ρ` (of `K_∞`) and `D.coefficientLie ρ` (of `𝔤`), is
  `ℂ`-linearly isomorphic to `harrisTensorCohomology` of `harrisPair` with the transported
  module on `V` and the same space `ℂ ⊗_K W` carrying the chart actions
  `cmHarrisRealCoefficientRep D C ρ` and `ξ`. It is
  `HarishChandraPair.cohomologyEquivOfSplitProjection` for the two maps of pairs, which are
  mutually inverse; the coefficient actions agree under the charts by the two previous
  bullets.

## The theorem

The statement's parameters do not include the section instances `[IsCMField F]` and
`[IsScalarTower ℚ F A]`, so the theorem omits them.

Given the hypotheses of the statement, `W` is finite-dimensional over `K` by
`AlgebraicRepresentation.finite_of_isIrreducible`, and `cmHarrisCoefficientCentralWeights`
gives a Harris differential `ξ` of `cmHarrisRealCoefficientRep D C ρ`. A nonzero class in
degree `i` on the actual pair gives one for `harrisPair` by `tensorCohomologyChartEquiv`. The
transported module is irreducible, admissible and, by hypothesis, essentially unitarizable,
so `cmHarrisMatsushimaRealReduction` gives an irreducible admissible unitarizable
`(𝔰𝔩_n(ℂ), 𝔨)`-module of `SU(n - 1, 1)` and an irreducible finite-dimensional representation
of regular highest weight with nonzero relative cohomology in degree `i`.
`specialUnitaryRegularVanishing` with `p = n - 1` says this cohomology vanishes unless
`i = p (n - p)`, and `(n - 1) (n - (n - 1)) = n - 1`.

The formalized argument is therefore chart transport followed by
`cmHarrisMatsushimaRealReduction` and `specialUnitaryRegularVanishing`. The two Library
results do not contain the classification of Vogan and Zuckerman: the first passes, in the
same degree, from `harrisPair` to its distinguished special unitary factor `SU(n - 1, 1)`,
and the second is a vanishing theorem for regular coefficients outside degree `p (n - p)`,
proved in the Library by harmonic methods. That vanishing is a consequence of Vogan and
Zuckerman (Compositio Math. 53 (1984), Theorems 5.5 and 5.6, printed pp. 74–75), and its use
in degree `dim S_K = n - 1` for these signatures appears in Kottwitz (Invent. Math. 108
(1992), printed p. 658). This module contributes the identification of the actual pair, its
modules and its coefficient system with those of the matrix chart.

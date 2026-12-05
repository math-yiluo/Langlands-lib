# The Euler–Poincaré function of Clozel and Delorme from four inputs

`harrisEulerPoincareFunctionReduction` proves
`HarrisEulerPoincareFunctionReductionStatement`: for a finite-dimensional
coefficient `ρ`, the four propositions

- `HarrisDiscreteSeriesPacketStatement` (module
  `Langlands.Shimura.PEL.HarrisKottwitzRealInputs`): for irreducible `ξ` with central
  character `χ`, the members of the discrete-series packet of `ξ^∨` with central
  character `χ⁻¹` are, up to equivalence, finitely many pairwise inequivalent
  representations `π_1, …, π_m`;
- `HarrisDiscreteSeriesPseudoCoefficientStatement` (module
  `Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs`): every essentially
  discrete-series representation `π₀` with central character `χ⁻¹` has a test
  function in `TestFunction σ χ`, finite under left translation by `K_∞`, whose trace
  on a tempered representation `π` with central character `χ⁻¹` is `1` if `π ≅ π₀`
  and `0` otherwise;
- `HarrisTemperedCohomologyVanishingStatement` (module
  `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`): the relative Lie algebra
  cohomology with coefficients in `ξ` of a tempered representation with central
  character `χ⁻¹` outside the packet vanishes in every degree (after Borel–Wallach
  I.5.3(ii) and III.5.1, III.5.2(iii); see Sources);
- `HarrisEulerPoincareTemperedExtensionStatement` (module
  `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs`): a test function, finite
  under left translation by `K_∞`, whose trace on every tempered representation with
  central character `χ⁻¹` is its Euler–Poincaré characteristic has no other trace on
  any representation with central character `χ⁻¹`,

together imply `HarrisEulerPoincareFunctionStatement` of
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`: for irreducible `ξ` with
central character `χ` and every Haar measure `μ` on the norm-one group, some
centrally covariant test function has trace `ep(π) = eulerPoincare D C ρ π` on every
representation `π` with central character `χ⁻¹`.

The module also proves
`harrisEulerPoincareTemperedExtension_of_function`: the conclusion
`HarrisEulerPoincareFunctionStatement` together with
`HarrisTemperedTraceDeterminationStatement` (module
`Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs`) implies
`HarrisEulerPoincareTemperedExtensionStatement`. So, given the determination of
traces by tempered traces, the extension input is equivalent to the conclusion
under the other three inputs.

## Auxiliary result

`isLeftCompactFinite_linearCombination`: a finite linear combination
`TestFunction.linearCombination c f` of test functions that are finite under left
translation by `K_∞` (`IsLeftCompactFinite`) is finite under left translation by
`K_∞`. Its underlying function is the sum `∑ᵢ cᵢ • fᵢ` in the space of functions on
`G`, and finiteness passes to zero, to scalar multiples and to sums
(`isFiniteVector_zero`, `IsFiniteVector.smul`, `IsFiniteVector.add`), by induction
over finite subsets of the index set.

## Proof of the reduction

Fix irreducible `ξ` with central character `χ` and a Haar measure `μ`.

1. The packet input gives `π_1, …, π_m`, pairwise inequivalent members of the
   packet, such that every member is equivalent to some `π_i`. Each `π_i` is
   essentially discrete series with central character `χ⁻¹`, so the
   pseudo-coefficient input gives a test function `f_i`, finite under left
   translation by `K_∞`, with trace `1` on tempered representations equivalent to
   `π_i` and `0` on the other tempered representations with central character `χ⁻¹`.
2. Put `f₀ = ∑ᵢ ep(π_i) f_i` (`TestFunction.linearCombination`). It is finite under
   left translation by `K_∞` by the auxiliary result.
3. Tempered traces. Let `π` be tempered with central character `χ⁻¹`. By
   `RealRepresentation.hasTrace_linearCombination` the trace of `f₀` on `π` is
   `∑ᵢ ep(π_i) · [π ≅ π_i]`. If `π ≅ π_i`, then `π` is equivalent to no other
   `π_j` (the `π_j` are pairwise inequivalent), so the sum is `ep(π_i)`, which equals
   `ep(π)` by `RealRepresentation.IsEquivalent.eulerPoincare_eq`. Otherwise `π` is
   not a member of the packet (every member is equivalent to some `π_i`), the sum is
   `0`, and `ep(π) = 0` by the vanishing input and
   `eulerPoincare_eq_zero_of_subsingleton`.
4. All traces. Let `π` have central character `χ⁻¹`. Since `f₀` is finite under left
   translation by `K_∞`, the integrated operator `π(f₀)` is trace class
   (`isTraceClass_integratedTestFunction_of_isFiniteVector`), so
   `hasTrace_iff_integratedTestFunction` gives a trace of `f₀` on `π`, namely the
   operator trace of `π(f₀)`. By step 3 the extension input applies to `f₀`, and it
   identifies this trace with `ep(π)`.
5. Central averaging. `exists_centrallyCovariant_average`, applied to `f₀` with the
   continuity of `χ` from `continuous_coefficientCharacter`, gives a centrally
   covariant test function with the same traces as `f₀` on every representation
   with central character `χ⁻¹`. By step 4 it has trace `ep(π)` on each such `π`.

## Proof of the converse

Given `HarrisEulerPoincareFunctionStatement` and
`HarrisTemperedTraceDeterminationStatement`, let `f` be a test function whose trace on
every tempered representation with central character `χ⁻¹` is the Euler–Poincaré
characteristic, and let `c` be a trace of `f` on a representation `π` with central
character `χ⁻¹`. Let `f_EP` be the centrally covariant function of the conclusion
and `f'` the central average of `f` from `exists_centrallyCovariant_average`, which
has the same traces as `f`. The difference `H = f' - f_EP`
(`TestFunction.linearCombination` over `Bool`) is centrally covariant
(`isCentrallyCovariant_linearCombination`). On a representation where `f` has trace
`z` it has trace `z - ep(π)` (`RealRepresentation.hasTrace_linearCombination`), so its
tempered traces are `0`. The determination statement then forces its trace
`c - ep(π)` on `π` to be `0`, so `c = ep(π)`. The hypothesis that `f` is finite under
left translation by `K_∞` is not used here.

## Sources

- L. Clozel and P. Delorme, *Pseudo-coefficients et cohomologie des groupes réductifs
  réels*, C. R. Acad. Sci. Paris Sér. I Math. 300 (1985), 385–387,
  `clozel-delorme-1985-pseudo-coefficients`. The construction follows the proof of
  Theorem 1.2(ii), whose statement is on printed p. 385. On printed p. 387 the proof
  observes that the Euler–Poincaré characteristic of a basic representation is nonzero
  only on discrete series with the infinitesimal character of `ξ^*`, and concludes that
  a linear combination of the functions of its Corollary 0.2 (pseudo-coefficients)
  solves the problem; here the coefficients are the Euler–Poincaré characteristics
  `ep(π_i)`. The passage to a fixed central character, with functions compactly
  supported modulo the centre and transforming under it by the inverse of the
  character of the representations, is the remark on a noncompact centre on the same
  page; in the Library's convention the test functions transform by `χ` and the
  representations have central character `χ⁻¹`.
- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de
  Lie réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990), 193–228,
  `clozel-delorme-1990-invariant-paley-wiener-II`. Theorem 3(ii), printed p. 213, gives
  a function with Euler–Poincaré traces on all Harish-Chandra modules of finite length.
  Its proof, printed p. 214, is different from the construction above: it shows that
  the Euler–Poincaré functional is additive, discrete and admissible and then applies
  Proposition 4 (§5.2, printed p. 212).
- A. Borel and N. Wallach, *Continuous Cohomology, Discrete Subgroups, and
  Representations of Reductive Groups*, 2nd ed., AMS 2000,
  `borel-wallach-2000-continuous-cohomology-2nd-ed`. Theorem I.5.3(ii), printed p. 17
  (vanishing of relative Lie algebra cohomology when the infinitesimal characters of
  the module and of the contragredient of the coefficient differ), and Theorem III.5.1
  with Corollary III.5.2(iii), printed p. 69 (nonzero tempered cohomology only for the
  fundamental series), are the sources of the vanishing input
  `HarrisTemperedCohomologyVanishingStatement`; its Markdown page in
  `Langlands.Shimura.PEL.HarrisEulerPoincareTraceInputs` explains the passage to the
  Harris group.

The Markdown page of `Langlands.Shimura.PEL.HarrisEulerPoincareFunctionInputs`
explains the route from these sources to the extension input.

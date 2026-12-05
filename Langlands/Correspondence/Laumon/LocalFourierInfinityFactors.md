# The two local Fourier factors of stationary phase on the punctured line

The Prop-valued `LocalFourierInfinityFactorsFromChartStatement` says that
`LocalFourierChartComparisonStatement` implies `LocalFourierInfinityFactorsStatement`, in the
same universe. The premise, from `LocalFourierComparison`, formalizes Laumon's Lemme (2.4.2.1),
printed p. 162, on the pointed charts. The conclusion, from
`LocalFourierInfinityInfinityVanishingReduction`, gives the two module identifications that
Laumon's proof of (2.5.4), printed p. 167, takes from (2.3.3.1)(iii) and (2.4.2.1). The theorem
`localFourierInfinityFactors_of_chartComparison` proves the implication. It uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`. This file does not prove the chart
comparison.

## The two singular points

For the phases \((0,\infty')\) and \((\infty,\infty')\), the target trait \(T_{\infty'}\) is the
trait at infinity of the dual projective line. Let \(D\) be the projective completion of the
source line over \(k\). The global chart is \(D\times_k T_{\infty'}\) over \(T_{\infty'}\), the
chart of stationary phase at infinity. Its strict special fibre is \(D\times_k\bar s_{\infty'}\), where
\(\bar s_{\infty'}\) is the geometric special point of the strict target trait.
`localFourierGlobalStrictPoint k φ` is the canonical lift (`rationalStrictChartPoint`) of the
image of the rational closed pair of the local product in this chart. It is a geometric point
of \(D\times_k\bar s_{\infty'}\) with the following properties.

- It lies over the geometric special point of the target (`rationalStrictPoint_comp_target`).
- Its image in the source projective line is the closed point of the source end trait,
  `endProjectivePoint k .zero` or `endProjectivePoint k .infinity` (`infiniteFourierSpecialToSource_globalStrictPoint_zeroInfinity`,
  `infiniteFourierSpecialToSource_globalStrictPoint_infinityInfinity`). The global chart map followed by the first projection and the base
  change of the projective line is the source trait map (`globalChartMap_source`), and
  `rationalStrictChartPoint_i_projection` computes the projection of the lift.
- That image is not in \(\mathbf G_m\), so the point lies outside
  \(\mathbf G_m\times_k\bar s_{\infty'}\). At the origin, the chart point of the closed point lies
  outside the basic open of the coordinate (`endTraitToChart_closedPoint_not_mem_basicOpen`).
  At infinity, the image is the point at infinity, which lies outside the affine chart
  (`endProjectivePoint_infinity`, `ProjectiveLine.range_infinity`).

These points therefore define two elements `gmOriginSingularPoint` and `gmInfinitySingularPoint` of
`infiniteFourierSingularPoints k (gmOpen k)`. They are distinct because one image lies in the
affine chart and the other does not.

## Degree comparison

`nonempty_localFourierGlobalStalkIso_of_chartComparison` fixes a phase \(\varphi\) and extracts the following data from the
chart comparison: a `LocalFourierSystem k`, and, for every input `K`, lisse `V` and
representative `e : LocalFourierRepresentative ℓ K V φ`, the comparison isomorphism \(\Theta\).
This \(\Theta\) identifies the pullback of the global vanishing cycles to the local strict chart
with the local vanishing cycles shifted by \([2]\). The local strict closed pair maps to the
global strict point (`localFourierStrictPoint_comp`), so the global stalk at that point is the
pullback of the global vanishing cycles along this pair. Derived sections over the point take
\(\Theta\) to an isomorphism, and `pointStalkShiftIso` moves the shift \([2]\) outside the
stalk. Finally \(H^{-1}(Y[2])\cong H^{1}(Y)\). Together these give an isomorphism from degree
\(-1\) of the global stalk to the degree-one local Fourier stalk `localFourierStalk ℓ ψ φ`.

## The two factors

For a lisse `F` on \(\mathbf G_m\) and \(K=j_!F[1]\), the module `FourierEndZeroExtension`
supplies representatives for the two phases:

- `zeroExtendedShift_originTraitIso F` for \((0,\infty')\), with the pullback of \(F\) to the
  punctured trait at zero;
- `zeroExtendedShift_puncturedInfinityIso F` for \((\infty,\infty')\), with the pullback of
  \(F\) to the punctured trait at infinity.

The degree comparison applied to these representatives gives the two isomorphisms of
`LocalFourierInfinityFactorsStatement`, at `gmOriginSingularPoint` and at `gmInfinitySingularPoint`. The degree
\(-1\) stalks there are the summands of Laumon's (2.3.3.1)(iii).

The source is `laumon-1987-fourier-weil`, SHA256
`c666e214ae586651b9f171f6a39d755e58f96379970ffa98bafb2d9be591fc8e`.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

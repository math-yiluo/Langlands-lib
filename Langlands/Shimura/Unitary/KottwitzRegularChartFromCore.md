# Regular Kottwitz charts in relative similitude coordinates

`RegularSimilitudeFundamentalLemmaOfCore` states that the regular spherical
and hyperspecial-unit fundamental lemmas for relative similitudes imply
`RegularSimilitudeSphericalFundamentalLemma` and
`RegularSimilitudeUnitFundamentalLemma`. The conclusion ranges over the
unramified Kottwitz charts of the two published statements. The relative
hypotheses range over characteristic-zero nonarchimedean local fields and
positive ranks.

For `X : UnramifiedExtensionDatum c θ l`, write \(F_0=\mathbb Q_p\) and
\(E_0=X.\mathrm{extension.field.Carrier}\). At a place \(i\) of the
totally real field above \(p\), write \(F_i\) for the corresponding
completion and \(M_i\) for the quadratic CM algebra over \(F_i\).
In `KottwitzCommonMultiplierChartComparison` the relative scalar extension
is \(F_i\otimes_{F_0}E_0\) and the coefficient extension is
\(M_i\otimes_{F_0}E_0\). The placement of the CM factors and their conjugation
are recorded by the labels of the matrix components. These include the
two exchanged components at each split place. The chart coordinate
comparison uses positive rank. The extension points use arithmetic
Frobenius, with the same degree \(l\) as `X`.

| Chart object | Ambient object | Comparison statement |
| --- | --- | --- |
| `LocalPoints` and `X.ExtensionPoints` | The products of the relative point groups over \(F_i\) and \(F_i\otimes_{F_0}E_0\) | `KottwitzCommonMultiplierChartComparison` identifies the chart with the two common-multiplier subgroups by topological group isomorphisms. It identifies the matrix coordinates, the scalar multipliers, the hyperspecial levels and the extension action. |
| Geometric regularity in `X.geometric` | Separability of the characteristic polynomial in each relative matrix component | `KottwitzGeometricRegularityComparison` compares the geometric condition with separability over every CM completion. The common-multiplier chart comparison also identifies it with `SimilitudeChartDatum.IsRegular`. |
| Stable conjugacy at a regular chart point, and `X.IsNormOf` | Ordinary relative stable classes and the relative stable norm fibre | `KottwitzRegularStableConjugacyComparison` expresses geometric conjugacy by multiplier equality and equality of the local characteristic polynomials. `KottwitzCommonMultiplierChartComparison` identifies both chart fibres, and `ChartNormFibreComparison` gives their scalar norm condition and class indices. |
| The chart's spherical functions and Satake norm | Product hyperspecial double cosets and the product normalized Satake transform | `ChartSatakeComparison` compares the transforms on the common-multiplier sublattice after extending the chart double cosets. |
| The chart orbital quotients with associated tangent measures | Ambient orbital quotients over the multiplier quotients | `ChartQuotientMeasureComparison` uses the Haar normalization on the level images and the transport of the associated centralizer measures. |

The geometric matrix components are obtained from the local ones by
scalar extension along the embeddings indexed by \(K\to\mathbb C\).
These indices cover the CM places over \(p\), and separability is
preserved and reflected by each field embedding. At a regular point
the characteristic polynomial determines the conjugacy class of each
matrix component. In split geometric coordinates each relative
centralizer is a product of a matrix centralizer and a scalar torus.
Its multiplier surjects onto the scalar factor, so the componentwise
conjugators can be chosen with a common multiplier.

The regular matching conclusions retain `centralizerSign`.
`CommutativeCentralizerSignStatement` supplies unit weights when the
ordinary and twisted geometric centralizers are tori. The orbital integral
reduction applies `Langlands.TraceFormula.orbitalIntegral_piTensor` to
tensor tests and extends the resulting product formula by linearity. The
associated tangent volume calibrates the transport of quotient measures.
The split-rank formula for the sign and the use of associated invariant
differentials are in Kottwitz, *Sign changes in harmonic analysis on
reductive groups*, printed pp. 289–290 and 296–297.
[Kottwitz 1983](https://doi.org/10.1090/S0002-9947-1983-0697075-6)

The chart comparison specializes Clozel's subgroup comparison for
stable orbital integrals and the normalized Satake transform,
*The fundamental lemma for stable base change*, §6.1, printed
pp. 282–285, with the spherical identity in Theorem 1.1, printed p. 256.
The common-multiplier and matrix-coordinate formulas arise from the
decomposition at the relative places above \(p\).
[Clozel 1990](https://doi.org/10.1215/S0012-7094-90-06112-5)

The unit identity and the measure comparison use Kottwitz,
*Base change for unit elements of Hecke algebras*, printed pp. 237–239
and 243–244, with the central quotient comparison in §4, printed
pp. 249–250.
[Kottwitz 1986](https://www.numdam.org/item/CM_1986__60_2_237_0/)

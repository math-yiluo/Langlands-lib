# Agreement of the two compact weighted character maps

`Langlands.Stabilization.Local.WeightedPadic.spectrumComparison` proves
[`SpectrumComparisonStatement`](SpectrumComparison.md). The comparison
uses the rational weighted character map in the original height coordinates
and the small spectrum on the image of the class map. The hypotheses on
the supplied spectral model and ambient equivariance are retained.

Write \(D\) for the original Levi height chart, \(e\) for its lattice
coordinates and \(D'\) for the chart with height \(e\circ D.\mathrm{height}\).
Let \(O\) be the source orbital chart. We apply
[`rationalPhiStatement`](RationalPhiProof.md) with both given coordinate
maps and the Haar probability on the real torus of the Levi height lattice.
This supplies unique existence on almost compact tests, the ambient
support identity and the compact formulas used below.
Write \(\Psi\) for `rationalPhiCompact` and \(J_\tau(y,f)\) for
`rationalCoefficient`.

## Coefficients and support

For a presentation \(\tau\) and compact Levi test \(g\), `SpectralInput`
identifies the model trace on \([g]\) with `TemperedOmega.traceAt`.
[`Spectral.heightCutoff`](../HeightCutoffProof.md) recovers the coefficient
at \(x\) as the ordinary twisted trace of \(1_{D'=x}g\).
`Schwartz.slice_includeTest` identifies the height multiplier in this
formula with the compact slice. Inserting a multiplier \(b\) in the
lattice chart thus multiplies the coefficient by \(b(x)\), by
`HeightChart.cut_point` and linearity. This proves trace support.

At \(x=e(y)\) the weighted coefficient is \(J_\tau(y,f)\) by the other
transform identity in `SpectralInput`. Every lattice point has this form.
The rational ambient support law uses the factor
\(b(\mathrm{leviHeight}(y))\), precisely the factor required by
`LeviSpectrum.projection` since \(e^{-1}(e(y))=y\). In particular the
translation in the ambient height is retained.

Each element of the small index has a witness \(\tau\) mapping to it.
Both transforms at that index use exactly the class `P.rep τ`. Hence the
two support computations apply to the small spectrum. The other four
parts of `Conditions` hold directly because the twist, orbit families,
vanishing sets and linear transforms on the class space are unchanged.

## Matching and equality

Take a representative \(\varphi\) of an almost compact class \(q\), and
write \(\varphi_y=1_{D=y}\varphi\). The component of \(q\) at \(y\)
is \([\varphi_y]\). Cutting this compact test at \(e(y)\) in \(D'\)
fixes it (`cut_same_slice`). The preceding coefficient computations give

\[
  Q.\mathrm{Matches}(f,q) \quad\Longleftrightarrow\quad
  \forall \tau,y,\qquad \tau.\mathrm{trace}(\varphi_y)=J_\tau(y,f).
\]

For the forward direction use the index of `P.rep τ`. For the reverse
direction take a witness for each index. The compact identity in
`RationalPhiLaws` gives the equations whenever \(q=\Psi(f)\).

Conversely suppose the equations hold. For each regular orbit \(p\),
take \(y=O.\mathrm{ht}(p)\). At every height \(z\) the compact test
\(\varphi_y\) satisfies

\[
 \tau.\mathrm{trace}(1_{D=z}\varphi_y)
 =1_{\{y\}}(z)\,\tau.\mathrm{trace}(\varphi_z)
 =J_\tau(z,f)\,1_{\{y\}}(z).
\]

This is exactly the hypothesis of the compact localization formula in
`RationalPhiLaws` for the multiplier \(1_{\{y\}}\). At \(p\) its value
is one, so the orbital form on \(\varphi_y\) equals the evaluation of
\(\Psi(f)\) there. The left side is the evaluation of \(q\) by definition
of `OrbitalChart.almost`. Since this holds at every orbit, `orbitalQuotient`
gives \(q=\Psi(f)\). Finally each map selected by `LeviSpectrum.phi`
satisfies `Matches` on its own values, so the equivalence gives equality
of linear maps by extensionality.

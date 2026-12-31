# Integrated comparison at a modulated test

`TraceInsertion.Statement` gives the integrated comparison used in
`PeakComparison.AtLevel` at a single iterate and translation. The source
is Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, pp. 1228–1230, in particular the passage from (1) to the
spectral expressions on p. 1230. It retains the ambient proper terms so
that the reduction of X.5.11, p. 1219, can be applied separately.

## The tests

`Presentation` uses the finite regular support and two finite cuspidal
places of `GeometricComparison.Expansion.Conditions`. The geometric
calculation uses `GeometricComparison.Statement` with its named inputs,
the finite realization, the real links and the evaluating family at
infinity. `Represents` ties the mixed orbital tensor to `LeviPeak.Cut.h`.
A common finite sum has almost compact representatives at the displayed
places and the prescribed units elsewhere. The local quotient maps give
`Infinity.h` and the functions give the uncut adelic test. The cut at
height zero supplies the compact test for the normalized discrete traces.

## Separate trace formula inputs

* The ambient family $b(p)$ consists of height modulations of the
  geometric test. At each frequency `AdelicEndoscopicFamily.TraceExpansion`
  gives the full invariant and individual stable spectral expansions on
  matching tests. `Ambient.ordinary` identifies the ordinary geometric
  expression with the integral of the invariant expansion.
* `Ambient.datum` assigns the triplet indices of the geometric formula
  to the displayed ambient data. The global coefficients agree on each
  fibre. `Ambient.stable` identifies each unweighted fibre sum of Levi
  orbit totals with the integral of the corresponding stable expansion.
  These stable integrands are assumed integrable.
* For the selected Levi `Presentation.trace` assumes the invariant trace
  formula once the series of height coefficients at zero is summable.
  Its discrete part is the sum of the integrals of `AdelicDiscreteModel.value`
  on the cut. Each integral has an integrability hypothesis. Its proper
  part is the integral of `ProperExpansion.invariant`. Almost everywhere
  in this external frequency `Presentation.split` supplies the local
  identifications of `SpectralInsertion.Splits` at two distinct finite
  cuspidal places. The identifications here incorporate the dependence on
  the external frequency in the forms evaluated on the mixed tensor.

The analytic trace formulas are inputs from the twisted trace formula
and the stable expansions from spectral stabilization. The statement
does not construct them or assert the existence of these presentations
for all functions. The normalization of the discrete coefficients is that
of X.5.1, pp. 1204–1206.

## Conclusion

The scalar of the geometric expansion equals the nonzero
$x=-|W(\tilde M)|^{-1}$ of `InsertionScalar` for the fixed adelic Levi
map. The proper part on this Levi vanishes almost everywhere and the
ambient matching tests satisfy the individual transfer conditions.
Write $\delta$ for `CentralComparison.difference` including all ambient
proper terms. Assuming summability of the Levi height series at zero
and integrability of $\delta$, the invariant ambient integrand is
integrable and
$$
  \int \delta(p)\,dp=x\sum_j\operatorname{height}(h,j,0).
$$
Here $j$ runs through the pairs of an infinitesimal character and an
outside Hecke character at the displayed level on the Levi.

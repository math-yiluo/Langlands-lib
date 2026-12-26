# Detecting regular orbital integrals at fixed central sign

The results combine `CentralOmission`, `CentralCoefficients` and
`OrbitProduct`. The transfer normalization is that of the elliptic example
in Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
Example 3.37 (pp. 74–75). The detection criterion and the restriction of the
quotient equivalence are consequences proved here.

## Detection

Let \(F\) be real or p-adic and \(\varepsilon^2=1\). Fix a test \(f_0\) on
\(\mathrm{SL}_2(F)\) of central sign \(\varepsilon\), a Borel Haar measure on
the group, and a family of nonsquares \(d_i\) with the individual measures
and normalization parameters of `CentralImage`. Suppose we compare tests
of this sign with \(f_0\) by recording

* their regular stable integrals, elliptic and split, and
* every character integral of each listed transfer.

`realCentralOrbitDetection_iff` and `padicCentralOrbitDetection_iff` show
that equality of these data forces equality of all regular orbital integrals
with those of \(f_0\) **if and only if** every nonsquare class occurs among
the \(d_i\). The index set may be empty or have repetitions.

Sufficiency follows from `OrbitSeparation`. For necessity choose an omitted
class. On its torus `exists_central_torus_test` gives an inversion-invariant
test with the prescribed transfer sign whose value at the identity is
the reference transfer value plus \(1\). Here every
continuous character belongs to the test space by real smoothness or p-adic
local constancy and compactness. Use the central omission theorem to realize
this test without changing the recorded data. Equality of all regular
orbital integrals would force the entire omitted transfer to agree, by
`SameRegularOrbits.realTransfer_eq` or `SameRegularOrbits.padicTransfer_eq`.
This contradicts the prescribed value, even though the identity is singular.

## Product of coordinates

`HasSignRepresentative` selects classes in a quotient of group tests that
contain a test of sign \(\varepsilon\). For a covering family,
`realCentralOrbitProduct` and `padicCentralOrbitProduct` give a bijection
between the selected regular orbital classes and pairs consisting of

* a regular stable class admitting such a representative, and
* a coefficient family satisfying `RealTransferCoefficients` or
  `PadicTransferCoefficients` and the support condition
  \(\theta(-1)=\kappa_i(-1)\varepsilon\) at each nonzero coefficient.

To restrict the equivalence of `OrbitProduct`, a representative of the
required sign gives both properties by the necessity of `CentralCoefficients`.
Conversely, take a sign representative of the stable class. The sufficiency
in `CentralCoefficients` realizes the specified coefficient family at this
stable class and sign. Injectivity of the unrestricted equivalence identifies
its orbital class. The coordinate lemmas compute the two projections on
representatives. These are equivalences of sets.

# Endoscopic local trace formula and the integral of epsilon

`RealEndoscopicTraceStatement` gives the chart argument of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
IX.8.6 and IX.8.7 (1), printed pp. 1127–1130 (PDF 567–570), using the
inversion of IX.4.4 (1), pp. 1044–1045. It concerns a fixed `RealKData.Torus`
chart with the normalized measure of `Chart` and test classes having a
representative with finite-dimensional span of two-sided compact translates.
The geometric tests `T.Aux` are smooth and have compact support in the
regular domain, in coordinates for the inverse character line.

## The transfer data

`TraceInversion` uses a `WallInversionChart`, its matching transfers and a
map from the geometric domain to the strongly regular locus of that chart.
`test` converts the ordinary Levi class into the coordinates of the K-space
inversion formula. Assume the evaluation at the embedded orbital distribution
is the distinguished column `gamma`. For each row $i$ the supplied Levi
distribution $\delta_i(x)$ evaluated against a test and divided by the
transfer factor $\Delta_i(x)$ must give `normalized` on that test. Thus
`RealWallInversionStatement` supplies inversion at the level of the Levi.
The factor in `TraceTransfer` is a unit. It can be assigned arbitrary
nonzero values off the domain where the auxiliary tests vanish.

For the weighted application assume a linear evaluation $\Phi$ on the
ordinary Levi dual. It agrees on transfer presentations with the sum of
`RealIntegralDatum.invariant` used to define `T.endoscopic`. On the
$\delta_i(x)$ its value on the compact-finite classes is the stable weighted
row in the corresponding `TraceTransfer`. These two compatibility conditions
express descent and identification of the individual weighted transfers.
They are additional inputs to the use of IX.4.4. The values of the extension
of $\Phi$ away from these distributions do not enter the calculation.

`TraceTransfer` uses the stable row of `RealStableTrace`, on the sum of
orbital generators in the stable chart. It requires a matching ambient
transfer carrying the tests into the image of the compact-finite classes,
and a measure-preserving identification $\xi_i$ with that chart. For each
row, assume the changed geometric test at $\xi_i(x)$ is
$c\Delta_i(x)^{-1}\varphi(x)$ with $c$ equal to `wall.scale`. The control
of this change, including any loss near the singular set, is part of the
`Piece` and its target control is that of the stable chart. Assume
integrability on each target chart and the stable trace expansions on these
changed tests. This includes the auxiliary character version of IX.8.5
invoked on p. 1129. The realization of the auxiliary spaces, transfer
factors, measure normalizations, analytic comparisons and the incoming
character matrices is supplied, including the integrability of the matrix
products.

## The two expansions

Use common Weyl-invariant affine indices with the analytic data of
`WeylTrace`, including bounded character approximation, and finite spectral
support for each test. The choice of a uniform finite family of affine
planes per elliptic pair is external to this fixed-index statement. The
premises also include the named results for estimates, character matrices,
finite combination, elliptic conversion, separation and Weyl averaging.

The Weyl average of the sum of the pushed stable coefficients is the unique
rapid symmetric expansion for `endoscopicPairing`, the integral in IX.8.6
(iv). In the bilinear convention of `AffineSpectrum` the symmetry uses the
character multiplier $r^{-1}$ if $g\sigma=r\sigma_g$. This agrees with the
literal scalar of IX.8.4 (3) for $r^2=1$.

Given an ordinary solution on the same indices, integrability of the
ordinary geometric products and the orbital identity `Realizes` for
`D.epsilon` on the finite tests, subtracting the ordinary coefficients
gives the unique rapid symmetric expansion for `epsilonPairing`. This is
IX.8.7 (1), before passage to pointwise kernels. The map used here is
`D.correction` minus `D.thetaDefect` as defined in `RealEpsilon`.

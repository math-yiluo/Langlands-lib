# Proper traces on the zero-height fibre

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1205–1206, integrate in the frequency variable for the
Fourier coefficient at zero. For each proper term the same coefficient
can be evaluated on the fibre of height zero. This is a consequence of
Fourier inversion with a summable bound for the diagonal.

`ProperFamily.fibreOp` takes an integrable test $k$ on the fibre and a
regular pair $i=(M,u)$. The operator is the compression to the selected
span of
$$
  \rho_P(k) M_{P\mid u.P}(0)\gamma_\omega.
$$
Here the source action includes the split character, the transfer and
standard operator come from `ProperFamily.terms`, and integration uses
the measure of `Slice`. In `ProperFibreStatement` the test is
$k(g)=\mathrm{splitTest}(f)(g,0)$. In particular the central determinant
normalizing $f$ does not enter the proper weight a second time.

For restricted tensors, given the slice inputs, realized proper data,
counted elliptic rows, and integrability on the group and on the fibre,
the statement asserts trace class of each such compression and equality
of its trace with the integral of the corresponding frequency traces.
It identifies the integral of `mwSum` for every realization of the
transfer and standard maps with the finite sum of these traces weighted
by the proper coefficients.

`ProperFamily.orbitSum` uses the semistandard weight of `arthurWeight`
multiplied by the size of the Levi orbit under the rational Weyl group.
The last equality assumes `LeviWeylCountStatement`. For the identity twist
this implements the weight conversion in Arthur, *The Endoscopic
Classification of Representations*, §3.1, (3.1.1), p. 124. It is a
conversion of coefficients for the displayed representatives. It does
not compare operators attached to different parabolic presentations.

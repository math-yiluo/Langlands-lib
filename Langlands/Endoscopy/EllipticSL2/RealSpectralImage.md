# The character integrals of real elliptic transfer

For the real elliptic SL₂ example, `realSpectralTransfer` is the complex
linear map sending a group test $f$ to
$$
  c_f(\theta) = \int_T (\operatorname{realTransfer}_{a,t} f)(z)\,\theta(z)\,dt(z).
$$
Here $T$ is the norm-one torus for a nonsquare real $d$, the group and
torus measures are Haar measures, $a$ specifies the additive character
and $t$ the pinning parameter. Scaling $a$ by $s$ multiplies the map by
`normWeight d s` and gives the same map as scaling $t$ by $s$. These
identities follow from `realTransfer_scale` and `realTransfer_scale_eq`.

The results derive from the elliptic geometry in T. Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.37, pp. 74–75,
and the comparison of covers and auxiliary data in *Covers of reductive
groups and functoriality*, §§4.5 and 4.7. The image assertions concern
integrals against torus characters. They do not identify distributions
with characters of representations of SL₂.

## Exact image and reconstruction

`exists_realSpectralTransfer_fixed_regular_iff` allows the regular elliptic
stable integrals and regular split orbital integrals to be fixed at those
of any given group test $f_0$. The possible $c_f$ are precisely the rapid
families satisfying $c(\theta^{-1})=c(\theta)$. Smoothness of transfer
gives the moment estimates by `rapidRealCoefficients_characterIntegral`.
Inversion symmetry follows by changing variables on $T$. Conversely,
`realCharacterSeries` constructs a smooth inversion-invariant test $g$
with the prescribed coefficients. `exists_prescribesRealOrbits_iff`
realizes it with the fixed integrals.

For any rapid $c$ and group test with the indicated fixed integrals,
`realSpectralTransfer_eq_iff_prescribesRealOrbits` identifies the equation
$c_f=c$ with the two formulas at every regular $z$ given by
`PrescribesRealOrbits`. In each formula the value is
$$
  \frac{1}{2}\left(S+\operatorname{classSign}(z,\delta)
    \frac{g(z)}{\operatorname{normWeight}_d(t)\,\operatorname{baseFactor}_{|\cdot|,\lambda_a}(z)}\right),
$$
where $S$ is the stable integral of $f_0$ with the compatible measures.
This uses both directions of Fourier inversion in `RealSeries`.

## Comparison

`exists_realTransfer_characterIntegrals_iff_rapid` proves the same criterion
for prescribing the integrals on the root cover and for all continuous
auxiliary characters at once, via `realTransfer_hasCharacterIntegrals_iff`.
For a separately given continuous genuine function and a family of
continuous auxiliary functions, `exists_realTransfersComparisonFamily_iff`
requires their character integrals to agree on a single rapid symmetric
family. The proof uses `realTransfersComparisonFamily_iff` to pass between
those equalities and the orbital transfer identities for the chosen
compatible system of measures.

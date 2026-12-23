# Radical displacement for real Levi elements

For a real block diagonal element $d$ with nonzero relative discriminant, write
$U$ for the upper block unipotent radical and $P$ for the parabolic. We use the
displacement $L_d(v)=d^{-1}v^{-1}dv$ to change conjugation into multiplication.
For any Haar measure on $U$ and continuous complex function $f$,
`integral_realParabolicDisplacement` gives

$$
 |D_{G/M}(d)|^{1/2}\int_U f(L_d(v))\,dv
   = \delta_P(d)^{1/2} \int_U f(v)\,dv.
$$

The proof uses `map_parabolicRadicalDisplacement_archimedean` with additive
Haar measures on rectangular matrix blocks. The coordinate measure is Haar
by triangular translation, so the equality for any Haar measure follows by
rescaling. The formula uses the Bochner integral with its usual zero value
outside the integrable case.

For a real diagonal $d$ with pairwise distinct entries, `realSplitDisplacement`
transports this map along the isomorphism from upper unipotents to the radical
of the singleton block shape. `integral_realSplitDisplacement` identifies the
relative discriminant there with the Weyl discriminant and the half-modulus
with `realSplitModulus`. This specialization supplies the factor needed to
pass from conjugation integrals to the split Abel transform.

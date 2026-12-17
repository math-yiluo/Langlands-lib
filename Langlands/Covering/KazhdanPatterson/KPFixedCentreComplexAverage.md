# Matching averaged convolution powers at a complex place

`IsCentreMeasurePair` compares the two full central measures at a complex
place of positive rank. Transport the ordinary measure $m$ to the scalar
group $F^\times$ by `scalarCenterContinuousEquiv`. A covered measure $p$
must integrate continuous functions that pull back along `centrePower` to
continuous functions of the scalar alone by integrating those scalar functions
against the transported measure. `exists_centreMeasurePair` applies
`exists_centreMeasure` to provide such a covered Haar measure for every
ordinary Haar measure.

Let $\chi$ and $\eta$ be continuous characters of the linear and covered
centres. Suppose that $\eta(\mathrm{centrePower}(b,a))=\epsilon(b)\chi(aI)$.
On a conjugate of the star with sign one, `star_eq_power` and `phase_power`
show that the phase is trivial. On translating by the centre the phase
contributes $\epsilon(b)^{-1}$, cancelling the coefficient in the character.
The matrix argument of the translated test is the power of the scalar
translate. Thus `IsCentreMeasurePair.coverIntegral` rewrites the covered
orbital integral of the central average as the ordinary orbital integral of the
scalar average of the power pullback. This uses the original quotient measure.

`IsCentreMeasurePair.powers_match` applies the result to `coverPower` at any
convolution index, for a rational element with regular semisimple $n$th power.
Compact support of the linear test and of the normalized target on the complex
matrix model gives joint support along the two scalar orbits by
`HasCompactScalarOrbitSupport.of_compact` and `.of_power`. The conclusion is
`kpTracePlaceMatch` after full central averaging, by `powers_scalar_transfer`
and `HasScalarOrbitalTransfer.average`. These are consequences of the radial
orbital identity and the split complex model in the Library.

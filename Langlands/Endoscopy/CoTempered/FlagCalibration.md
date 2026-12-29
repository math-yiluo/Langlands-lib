# Calibration on the maximal radical

In the comparison of maximal and refined integrals in AGIKMS, Theorem 6.5.1, the quotient measure of each standard integral must have the prescribed normalization. This module reduces that identification to the mass of one measurable set of finite positive volume, such as a compact open orbit.

`StandardIntegral.map_eq_of_mass` pulls a measure back by a homeomorphism. Equivariance for right translations makes the resulting measure right invariant. Positivity on open sets and finiteness on compact sets permit the use of right Haar uniqueness. The test volume determines the remaining scalar.

`StandardIntegral.back` takes an element of the maximal radical to the pulled-back target radical by inverse conjugation. `chart_back` identifies its quotient class after Weyl translation. Since `back` is multiplicative, right invariance on the original quotient implies the equivariance needed for the mass argument. `measure_of_mass` proves equality with the prescribed pushforward on the Weyl quotient. `Radical.ofMass` uses it to construct the measure and inducing data needed for the weak integral.

`Reflection.chart` supplies the required homeomorphisms when the radicals are the maximal pair or the refined pair. The maximal intersection is trivial by opposition. The refined case follows by composing with the comparison of the two quotients. This leaves the numerical mass, right invariance, the identification of the radicals and representative, and compatibility of the inducing maps as inputs.

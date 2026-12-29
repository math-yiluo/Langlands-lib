# Recovering the ordinary array

`twistedSpectralMaps` constructs the ordinary array used in
Mœglin–Waldspurger, vol. 2, VIII.1.5(1), pp. 945–946, and
vol. 1, II.1.6, pp. 197–198.

For each strict inclusion `entry` takes a continuous dual projection
from `SpectralSupportLaws`. Central equivariance gives weighted support,
and the realization by imaginary twists of the unitary traces gives
trace support. Applying `SpectralPhiLaws` with these support properties
yields the proper map, the level bound and the multiplier law of
II.1.7(1), p. 198. The formulas use the given source Haar measures and
the probability Haar measures on the imaginary tori. The affine projection
of the inclusion agrees with the projection for the compact recursion.
Surjectivity of the common trace indexing and equality of the trace
functionals give the characterization of each output by all the common
slice traces.

Outside the strict incidences, composing the compact array with the
inclusion into the almost compact classes supplies the zero entries and
the diagonal. For \(l<g\), `assemble` tests the sum of lower terms at
each slice trace for \(l\). The summand at \(l\) contributes the ordinary
compact trace, those at \(l<k<g\) give the weighted coefficients, and
the other summands vanish. The scalar conjugation identity and the
characterization just proved identify the sum with the proper map at
the conjugation difference. In the other cases the lower terms vanish
and the diagonal kills the difference by hypothesis.

The resulting maps are unique by the same characterization for strict
incidences and the prescribed values elsewhere. Finally `twistedInvariant`
gives the unique invariant family and the compact theta expansion of
vol. 2, VIII.1.9(1)–(3), pp. 954–955. This last step retains the
measured presentation with its neutral centralizer measures, discriminants
and dual bottom Levi line.

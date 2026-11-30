# Trialitarian D4 isotropy over totally complex number fields

`numberFieldTotallyComplexTrialitarianTypeD4Isotropy` proves
`NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement`: over a totally
complex number field, a simply connected absolutely almost-simple group of
actual type \(D_4\) whose star action moves every leaf has positive split rank.

The proof composes three Library results.

- `totallyComplexQuasiSplitTrialitarianCocycleVanishing` proves that every
  finite Galois cover cocycle of a simply connected, absolutely almost-simple,
  quasi-split trialitarian group over a totally complex number field is a
  coboundary on that cover.
- `numberFieldTrialitarianQuadraticQuasiSplit_of_totallyComplexVanishing`
  turns this vanishing into `NumberFieldTrialitarianQuadraticQuasiSplitStatement`:
  the group becomes quasi-split over a totally imaginary quadratic subfield of
  the separable closure.
- `numberFieldTotallyComplexTrialitarianTypeD4Isotropy_of_quadraticQuasiSplit`
  derives positive split rank from quadratic quasi-splitting. It uses an
  opposite-Borel torus over the quadratic field and a quadratically split
  simply connected subgroup of type \(A_2\), whose Hermitian presentation is
  isotropic over a totally complex field.

This is the trialitarian case of Theorem 6.26 in Platonov and Rapinchuk,
*Algebraic Groups and Number Theory* (1994), §6.6, printed pp. 353–354. That
argument takes the quadratic quasi-splitting field from Proposition 6.15(2),
§6.5, printed p. 334. The Library's quadratic quasi-splitting statement is
Lemma 6.29, printed p. 373, which also makes the quadratic field totally
imaginary and linearly disjoint from the field of the star action. The book
proves that lemma on printed p. 374 by adapting the proof of Proposition 6.15.

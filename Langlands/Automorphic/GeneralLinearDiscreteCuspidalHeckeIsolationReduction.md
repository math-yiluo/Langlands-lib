# Discrete cuspidal Hecke isolation from constituent recovery

`Langlands.Automorphic.DiscreteHeckeIsolation.generalLinearDiscreteCuspidalHeckeIsolation_of_residual_isobaric_data`
proves `GeneralLinearDiscreteCuspidalHeckeIsolationReductionStatement.{uV}`. It uses the
residual-isobaric Hecke data and cuspidal Euler constituent recovery at the same arbitrary
factor universe. `generalLinearCanonicalCuspidalFormClass` provides the classes of all forms
of the specified realization `S`.

The local comparison composes the injection from an actual local component of a cuspidal
spectral presentation with an injection into a representation carrying a given Hecke
character. The composite lifts to the smooth part. Its map on spherical fixed vectors
is injective and commutes with the spherical corner by `Hecke.cornerAction_intertwiner`.
The image of a nonzero fixed vector therefore satisfies both scalar equations. Cancelling
this vector identifies the values of the Hecke character on the standard diagonal double
cosets with the normalized scalars of the presentation. Those scalars determine the
Euler polynomial by `Unramified.eq_of_standardHeckeScalar_eq`.

If `P` were outside the canonical cuspidal subspace, the residual hypothesis would attach
to it a system whose Euler polynomials are products from more than one cuspidal class. At
each place outside the exceptional sets of that system and of `S`, the two characters on
`P` agree by evaluation at a nonzero spherical vector. The standard scalar comparison
then gives the Euler polynomials of `S` at these places. The contradiction is
`HeckeIsolation.not_sameEulerPolynomials_of_card_ne_one` applied to constituent recovery.

Once `P` is cuspidal, `generalLinearCanonicalCuspidalSummandRealization` gives an actual
cuspidal realization `R` with class map of dense image in `P`. Its local intertwining
equations give the comparison map on the Hilbert side. The hypothesis on the common
Hecke character and the local comparison identify the Euler polynomials of `S` and `R`
outside a finite set. Singleton constituent recovery, through
`HeckeIsolation.eq_of_sameEulerPolynomials`, identifies the full operator classes.
`cuspidalOperatorMultiplicityOne` makes their realized spaces equal. Uniqueness of the
`L²` class of a fixed form identifies the class map's range with the classes defining
`cuspidalRealizationClosure`. This range is already linear, so taking its closure gives
exactly `P`.

The source for constituent recovery is Jacquet–Shalika, *On Euler products and the
classification of automorphic forms II*, Theorem 4.4 and proof, p. 809 (PDF p. 34),
`jacquet-shalika-1981-euler-ii`, SHA-256
`4d3f68841a558631a1624482d497665c2b52059bb9e0b7333948b8d1610b57d8`. For the residual spectrum
and cuspidal multiplicity one, see Getz–Hahn, *An Introduction to Automorphic Representations*,
§10.8, pp. 289–290 (PDF pp. 301–302), and Theorem 11.4.3, p. 303 (PDF p. 314),
`getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.

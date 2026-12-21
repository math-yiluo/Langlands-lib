# A single orthogonality condition for the global lift

`KPFixedCentreStarBoundStatement` is an internal sufficient condition for
the fixed-centre variant of Flicker–Kazhdan, *Metaplectic correspondence*
(1986), §28, pp. 105–106. It uses character nonvanishing at elliptic
powers, motivated by the ellipticity condition on p. 80. This module
states the condition and proves a conditional reduction of the global
theorem. It does not establish the condition.

## Orthogonality condition

Take the number field, cover, compatible completions, finite nonzero
invariant quotient measure, ordinary cuspidal realization, irreducible
metic witnesses, split-centre and spherical conditions, and compatible
characters of `KPFixedCentreIrreducibleMeticGlobalLiftStatement`. Assume
finite local character lifts for these data and matched powers at infinity
for this index. Choose distinct finite places $a,b,w$ with discrete
series witnesses, with a supercuspidal witness at $a$.

The required conclusion `HasStarMultiplicityBound` excludes an orthogonal
pair of genuine discrete subspaces in the prescribed central sector, both
matching at almost all finite places and both admitting nonzero star
character values at $b$. The first must match the source at $a$. The
second need only have a lift to some essentially square-integrable ordinary
representation there. Neither is assumed to match at $w$. At $b$ the
character condition does not require exhibiting an essentially
square-integrable lift.

## Reduction

`full_in_expansion_of_starBoundStatement` uses the condition twice, with
$b,w$ interchanged the second time. `eventually_orbitalProducts_of_powers`
and `HasSectorOrbitalProducts.listed` give the two selection properties in
any one sector expansion. `HasListedWeakLifts.full` then produces a
summand matching everywhere.

`globalLift_of_double` assumes this orthogonality statement, the
irreducible metic local lift theorem, and matched powers for spherical
sources on double covers over fields with a real place. The other
archimedean cases follow from `hasMatchedSourcePowers_of_double`. Local
existence supplies the character lifts and the local targets for the
spanning family in `exists_nearSpectrum`. Using that family and the
bound for $(a,b)$, `uniqueFiniteLift_of_expansion` promotes full lifting
in each expansion to the exact existence and uniqueness conclusion for
the prescribed central character. In particular, uniqueness applies to
all weak lifts with elliptic components in the sense of ordinary
essentially square-integrable witnesses at $a,b$.

`globalLift` specializes the remaining archimedean input from
`KPTraceArchPowersStatement`. Both versions leave local existence and
the orthogonality statement as explicit hypotheses.

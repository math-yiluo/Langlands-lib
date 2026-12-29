# A spectral criterion in one complete orthogonal family

`KPFixedCentreExpansionBoundStatement` is an internal sufficient condition
for the fixed-centre form of Flicker–Kazhdan, *Metaplectic correspondence*
(1986), §28, pp. 105–106. It comes from the description of failure in
`uniqueFiniteLift_iff_no_expansion`. The criterion uses elliptic power
tests as in `KPFixedCentreExceptionalExpansion` and the star values
motivated by the character condition on p. 80. This module states the
criterion and proves two conditional implications.

## The criterion

Take the arithmetic data of `KPFixedCentreIrreducibleMeticGlobalLiftStatement`,
including the compatible full central character, nonzero finite invariant
measure, compatible completion maps, spherical cuspidal source trivial on
the split centre and irreducible metic witnesses. Assume finite local
character lifts and matched powers at infinity for this source. For each
triple of distinct finite places $a,b,w$ with discrete series witnesses
and with a supercuspidal witness at $a$, require one pairwise orthogonal
family of irreducible subrepresentations spanning the discrete part after
closure, with the following properties.

* At most one member is a weak lift in the specified central sector and
  elliptic at $a,b$. The same bound holds for $a,w$. Here a weak lift
  matches at almost all finite places, and ellipticity requires a lift to
  some essentially square-integrable ordinary representation.
* For each finite $Y$ omitting $a$, restrict to weak lifts matching outside
  $Y$ and nonelliptic at both $b,w$. A single elliptic power test at $w$
  detects only finitely many distinct isotypic characters at $b$, and
  likewise with the places exchanged (`HasFiniteDoubleTypes`).
* `HasExceptionalExpansion` fails. This excludes a pair of single
  exceptions at $b,w$ with the simultaneous expansion of their detected
  matching characters described in `KPFixedCentreExceptionalExpansion`.
  The expansion uses one system of coefficients for all test pairs, on
  members nonelliptic at both places but admitting star values at both.

## Implications

`globalLift_of_double` obtains finite character lifts from
`KPIrreducibleMeticLocalComponentLiftStatement`. It requires matched
powers for spherical sources on double covers over fields with a real
place and applies `hasMatchedSourcePowers_of_double` for the general
case. Apply the criterion to the three places in the global statement.
`uniqueFiniteLift_iff_no_expansion` in its supplied family then gives
existence and uniqueness in the precise sense of the global statement.
`globalLift` takes the remaining input at infinity from
`KPTraceArchPowersStatement`.

Conversely, as a comparison of sufficient conditions,
`KPFixedCentreStarBoundStatement.expansionBound` derives this criterion
from the star multiplicity bound. Choose a complete orthogonal family
and restrict to the specified sector. The star bound in both orders
supplies a full member by `full_in_expansion_of_starBoundStatement`.
An elliptic competitor at $a,b$ has a star value at $b$, so the bound
forbids orthogonality to the full member. They coincide, and the same
argument applies at $a,w$. Uniqueness for $a,b$ excludes the exceptional
expansion. Finally, `star_of_isotypic_test` realizes the isotypic
character as a local trace and obtains a star value from its detection.
Hence in either order any two members detected in the finiteness test
coincide by the star bound, since both match at $a$. This proves
`HasStarMultiplicityBound.finite_opposite` and gives the required
finiteness.

Neither the spectral criterion nor the global correspondence is proved
unconditionally here.

# Descent to the faces of one centralizer cover

`Measures.matched_descent` combines the integral and transfer calculations
of Waldspurger, *Le lemme fondamental pondéré tordu*, §5.4, pp. 153–155,
in the setting of the centralizer arrangement. The field is a
nonarchimedean local field in `Type` of characteristic zero.

## Identifying the Lie factors

`MatchedFamily` specifies one `LieOrbitFactor` with a map from the Lie
algebra of the common simply connected Levi into its space. Each twist
has a `MatchedExpansion` and a rational equivariant map of pointed spaces
to the common orbit. The maps must respect the coordinates of the
alignment. The characters must pull back along the induced maps of
locally constant cohomology, and the base values must agree. The character
of the alignment must restrict to the Levi character, the neutral
subgroups must transform by conjugation, and the multipliers must be those
computed at the matched pinnings.

`at_index` applies the point equality in the alignment. The transporter
constructed in `MatchedExpansion` puts the refined point in the stable
orbit, so `LieOrbitFactor.Transport.factor_eq` gives equality at that
point. Consequently `expansion` obtains `ClassDescent.FactorExpansion`
from `MatchedExpansion.factors` for the same Lie factor on every face.
These arguments use no orbital integral values.

## Combining the expansions

Assume closedness of the toral orbits, the cover Lie projection,
reduction and torus measure statements, exponential decomposition, and
comparison of the induced regular presentation. The geometric inputs are
the cover cells, twist and class charts, Jordan points, compatibility of
the compact levels, agreement of stabilizer measures, and evaluation of
the original distribution by the weighted integral for each orbit pair.
The class sets in each twist have finite enumerations.

`original_expansion` supplies heights, normalized measures on the common
orbits, measures for the face integrals and the integral expansion for
any choice of factors. Apply `classDescentStatement` with the factors
just constructed. This groups the group transfer terms into the Lie rows
indexed by twist and face, scaled by $\kappa_y/n$ for $n$ twists. If both
extension points belong to their prescribed cosets and the relative
constant is one at every twist, `normalized_one` makes every multiplier
one. The second grouping then uses just the face rows with their original
scalars. Both groupings are fibre identities in the sense of
`LieDescentRow.Groups` and use the same measures. The existence of the
input charts, pinnings, and absolute normalization is separate from this
conditional comparison.

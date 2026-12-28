# Rational orbit coordinates on geometric distributions

This is a derived construction for the geometric distributions of Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1, pp. 119–120. It gives a linear extension procedure for values
specified one orbit at a time, as needed for the limiting prescription of
II.1.2, pp. 185–187.

For an `OrbitalSpace` with point measures `M`, `RelevantOrbit` is the image
in the rational orbit quotient of the points whose stabilizers lie in the
kernel of the character. `basicValue` takes one representative and uses the
normalization of its point measure. Assume the space of class labels is
locally compact, Hausdorff and totally disconnected.

## Independence

In a finite relation, fix one orbit and a test on which its integral is
nonzero. Such a test exists by the support assertion for its orbital
measure. A clopen set about its class label excludes all the other labels
occurring in the relation. Within the chosen fibre `cut_sequence` gives
tests which eventually agree pointwise with the given test on the orbit
and eventually vanish pointwise on the remaining orbits of that fibre.
Cut these tests down by the inverse image of the clopen set. They remain
bounded in absolute value by the original test. The convergence theorem
`tendsto_at_orbit` gives convergence of each integral. Taking the limit of
the finite relation leaves just the chosen coefficient times the nonzero
integral. This proves independence without requiring the orbits to be closed.

## Spanning and extension

For a unitary character `proportional` identifies the line of any given
point measure with the line of the chosen representative, and `span`
identifies the span of all the point measures with the geometric dual.
`orbitalBasis` transports the basis of the span across this equality.

`extendValues` first uses the basis of the span to interpolate values in
any complex vector space. It then chooses a linear extension to the full
algebraic distribution space. For a unitary character `eq_on_geometric`
proves that any two such maps agree on geometric distributions when they
agree on the chosen basic values. Neither canonicity on the entire dual nor
a canonical normalization of orbit measures is asserted.

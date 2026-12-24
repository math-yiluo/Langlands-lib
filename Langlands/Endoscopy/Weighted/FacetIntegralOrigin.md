# Paired hyperspecial origins

`TestPinning.pairedOrigins` gives the origin charts for the two
integral characteristic functions in the introduction to Waldspurger,
*Changement de caractéristique et intégrales orbitales pondérées*.
It uses the common unramified descent of §§1.1–1.5 and the lattice and
grade construction of *Endoscopie et changement de caractéristique*,
§§2.1–2.3. The result is a comparison of models and tests.

## The data at one origin

An `Origin` consists of an expansion of a test pinning realizing a
transport, admissibility at position and depth zero, a special base
whose model is the original integral model, and rational coordinates.
The lattice at zero agrees with the model Lie lattice and inflation
of the constant one function on the finite grade is its indicator.

For a realized expansion on an integral datum at good characteristic
and within the rank bound, `origin` constructs these data. It applies
`testFixer` and `testSpecialStatement` to the given model, takes the
coordinates of `Chart.Realizes.coordinates`, and uses
`testLatticeStatement`, `origin_admissible` and `inflate_integral_iff`.
Specialness supplies a maximal split torus in the apartment. Every
full reduction at this origin has the model subgroup as its compact
and gives the same test by `Origin.realizesTest`.

## The two fields

Take two integral local Levi data for the same absolute datum, root
subset, finite group and action. For an integral `LocalLieFamily` the
needed integrality is `LocalLieFamily.Integral.pinning`. The original
ambient pinning is available as `TestPinning.original`. The theorem
allows any pair of test pinnings with a bijection of their simple
supports respecting the ambient indices. The two tame frames must
realize the same residue Galois quotient.

`TestPinning.matched` gives matching with identity normalizer corrections.
Choose common words by `pinnedExpansion` and use the two realizations of
`PinnedData.Matched.transport`. The two applications of `origin` give
the prescribed models with these words and this transport. The weight
action is the given unramified action by `pinnedWeight` and
`TestPinning.weight`. Finiteness at zero follows from `finiteGrade`.
`Chart.Realizes.common_grid` supplies one positive denominator prime to
the residue characteristic for the transport and both coordinate systems.

Two further conclusions take a `CommonModel` at the origin as input.
`Origin.common` obtains the two integral tests and the common grading
with both nilpotent support properties. The first special base gives
the maximal split torus needed for `Grading.Split`. `Origin.actions`
uses `finite_integralPerm_range` and `integralPerm_range_eq` to identify
the finite images of the given model subgroups acting at all depths.

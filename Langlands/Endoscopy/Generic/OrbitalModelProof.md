# Proof of the orbital model statement

The theorem `orbitalModel` proves `OrbitalModelStatement` from the module
`Langlands.Endoscopy.Generic.OrbitalModel`, at the statement's universe levels. Write
`N` for the fiber `χ ⁻¹' {χ 0}`. The proof has two parts. It uses two results of the
Library. The first is `quotientOrbits`, the proof of `QuotientOrbitsStatement`, with
the lemma `QuotientOrbital.descend` from the same module
`Langlands.Endoscopy.Generic.QuotientOrbitsProof`. The second is `orbitScaling`, the
proof of `OrbitScalingStatement` in `Langlands.Endoscopy.Generic.OrbitScalingProof`.

## Topology of the vector space

The vector space `Y` is finite-dimensional over the local field `F` and carries the
module topology. The proof first records the topological structure this gives: `Y` is
Hausdorff, locally compact and second countable, it is a topological additive group,
and it has an exhaustion by compact open sets. It is also totally disconnected, since
a linear isomorphism with coordinate space is a homeomorphism and `F` is totally
disconnected. `QuotientOrbital.descend` needs these instances.

## The invariant fiber

The first part proves `D.InvariantFiber χ`, which does not involve any coefficient
arrays. Continuity and invariance of `χ` are hypotheses. The fiber `N` is closed
because it is the preimage of a point under the continuous map `χ`.

For `CharacterGerm.FiniteCone`, the proof gives `Y` its Borel measurable structure;
nothing else uses it. Let `S` be the union of the ranges of the regular
representatives `x` and of the lower representatives `z`. It is finite because both
index types are finite. For each point of `S` the proof chooses a distribution of the
germ. At a point `x a` it chooses `D.regular a`, and at a point `z j` it chooses
`D.lower j`. The first component of `QuotientOrbital.descend`, applied to the
corresponding hypothesis `QuotientOrbital`, gives `OrbitSupport` for each chosen
distribution. So its support is the closure of the orbit, and translation by every
element of `G` leaves it unchanged.

The finite set is `S`, and the distributions are the ones chosen. The hypothesis
`N = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j)` gives `N = ⋃ y ∈ S, orbit G y`, after
the union over `S` is split over the two ranges. For each `y ∈ S`, the chosen
distribution lies in the range of the regular or of the lower distributions. Since
its support is the closure of the orbit, it is supported on that closure, and its
support contains the orbit. It is invariant under translations.

The two homogeneity laws, `SquareHomogeneous F (D.regular a) D.dim` and
`SquareHomogeneous F (D.lower j) (D.lowerDim j)`, come from `orbitScaling`. It is
applied to the hypotheses `QuotientOrbital` and `OrbitModulus` at each regular and
each lower representative.

## Any expansion with these distributions

The second part fixes a measurable structure with `BorelSpace Y`, an additive
character, a symmetric nondegenerate pairing, an additive Haar measure, a family of
characters, a chart sending `0` to `1` and coefficient arrays `c`, `c'` for which
`D.withCoefficients c c'` satisfies `AtOne`. Call the resulting model `A`. The
coefficient arrays change only the coefficients, so the model has the same regular
and lower distributions, dimensions and representatives as `D`.

Each regular and each lower orbit lies in `N` by the covering hypothesis. Then
`quotientOrbits` applies to `A`, `z` and the closed set `N`, using the hypotheses on
closed complements, distinct regular orbits, disjointness from the lower orbits and
the two families of quotient formulas. It gives the following:

- `A.Orbital`;
- `InvariantOrbital G (x a) (D.regular a)` for each regular index;
- for each regular index `a`, the point `x a` lies in the support of no
  other regular distribution and of no lower distribution.

The proof then reads off the five conclusions of `GermPreparation`.

1. `A.OrbitFiber χ` takes the lower representatives to be `z`. Its other conditions
   are hypotheses of the statement.
2. `A.Orbital` comes from `quotientOrbits`.
3. `InvariantOrbital G (x a) (D.regular a)` for each regular index comes from
   `quotientOrbits`.
4. `A.D.InvariantFiber χ` is the invariant fiber of the first part, because it
   depends only on the distributions and dimensions, which the coefficient arrays do
   not change.
5. Fix a regular index `a`, a subgroup `U` and a character `ξ`, and assume
   `GermModel.Lattices A a U ξ`. `GermModel.AtOrbit A a U ξ` has four conditions. The
   first two say that `x a` lies in the support of no other regular distribution and
   of no lower distribution; these are the support exclusions from `quotientOrbits`.
   The last two, the Whittaker lattices and the multiplicity bound, are the two
   conditions of `GermModel.Lattices A a U ξ`.

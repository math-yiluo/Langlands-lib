# Absolute roots on a fixed Levi center

This is a derived construction for the central shifts in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.1, pp. 300–301 and II.4.4–8, pp. 303–309, with the prime bound of
I.6.1 (Hyp), p. 157. The orbit calculation uses the model of
`RestrictedCharacters` and `PairedArcs`.

For an invariant cut $M$, choose a basis $b$ of the image of the absolute
character lattice on the fixed Levi flat. `Characters.rootLabel` takes an
absolute root $i$ to the coordinate vector of its image in this basis.
The root index type lies in `Type` and may be empty. The projected root
set on the ambient fixed space must satisfy `IsRootSet` to form the row.

* `rootLabel_action` proves invariance under every element of the acting
  group by evaluation against fixed cocharacters. `rootLabel_opposite`
  computes the label of the image of $i$ under its own reflection.
* `characters_eq` identifies the chart characters with the distinct
  nonzero labels, using `label_relativeRoot` for the second projection.
  Thus `characters_neg` holds even if several roots have the same label.
* `restrictedCharacters` keeps the full absolute index set, including
  roots whose labels vanish. Its permutation is induced by a specified
  group element. Hence the period entering a norm is computed before
  projection. `restricted_card` identifies the count with `Nat.card D.I`.

The constructor assumes `SmallRootCoordinates` for the nonzero labels.
It uses the resulting independent directions as the columns of the
coefficient table. Each column goes to its own direction, and its mark
for a given root is the absolute value of that coefficient. These columns
encode the grouped expansion. The construction does not identify the
columns with absolute simple roots. A zero label gets all coefficients
zero. For a target family and integral matrix the hypotheses require
exclusion of zero from the target, integral lifts separating the matrix
rows and pullback of each target character to an orbit sum or twice one.

`restrictedArcs` applies `RestrictedCharacters.pairedArcs` with symmetry
and the absolute root count bounded by the ambient dimension. It uses
`ExponentialBound` in characteristic zero. `PinnedShifts.compare_cut`
specializes `compare_projected` when the ordinary projected chart covers
the source family. The chart already supplies the other inclusion, so
symmetry follows without a separate assumption at small primes. This gives
finite orbital support of the transfer and the equality of unit values on
stable finite orbital distributions, with the same Haar choices as in
`compare_projected`. The pinned shifts, ordinary and auxiliary projected
charts, twisted root restriction and regular identity remain hypotheses.

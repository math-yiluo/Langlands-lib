# Finite coordinates for the full shape

`CM.Family.finiteRows` constructs an ordered tuple of local classes in the
sense of `ProductGlobalization`. The underlying `Family.coordinates` are
characters of the multiplicative group of the base completion. The
construction takes a family of fields on the negative rows and uses the
following choices at the place in question.

* For each line, the only coordinate is its character `rowDet` from
  `ProductCMRows`.
* On an orthogonal plane use a `LocalPair` for the upper character. The
  class of this pair is the one described in `ProductCMModel`.
* On a symplectic plane take a supplied nonzero complex number $a$.
  The coordinates send an element of order $m$ to $a^m$ and $a^{-m}$.
  Both are trivial on integral units and their product is one.

Here order means the additive valuation in `orderCharacter`. The Weil
argument is evaluated via `diagonalRep` with the inverse geometric
reciprocity convention of `ProductFiniteModel`. The class does not depend
on the chosen local pairs for the same upper characters or on replacing
any of the symplectic inputs by their inverses. `finiteRows_eq` uses
`LocalPair.parameter_eq` on orthogonal planes and a permutation of the two
coordinates on symplectic planes.

## Ramification and the finite prescription

`coordinates_spec` proves three facts row by row. The determinant is the
specified local character, at most one coordinate ramifies, and a coordinate
ramifies exactly when the determinant of that row ramifies. In the plane
case the last two conclusions use the precise second-coordinate criterion
of `LocalPair.ramified` and `AuxiliaryField.determinant_unramified`.

If two occurrences ramify in the whole tuple, `rowDet_sparse` first
identifies their rows. The within-row bound then identifies the coordinates.
This proves `coordinates_sparse` on the dependent sum counting occurrences.
`mem_exceptional_coord` identifies the union of ramification sets with
`F.exceptional`. By `finiteCondition_iff` a lift having these determinants
and finite classes and containing this exceptional set satisfies
`FiniteCondition` at the place. The construction makes no assertion of
cuspidal realization of the prescribed classes or of endoscopic image.

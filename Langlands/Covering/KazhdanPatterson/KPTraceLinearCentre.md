# Local constraints on the linear central character

For the ordinary cuspidal realization in `KPTraceComparisonStatement`, let
$\chi$ be a central character on the idele class group. At a finite place $v$,
`kpTraceLocalCharacter v χ e` pulls $\chi$ back along the inclusion of that
place, transporting a unit by the inverse of the given completion equivalence
$e$. This uses the same direction of transport as the restriction of the
local representation in `IsCuspidalRealizationLocalComponent`.

`eq_kpTraceLocalCharacter` identifies the scalar character of such a local
component with this pullback. The action of a finite scalar in the global
realization is computed by
`finiteIdeleInclusion_mem_centralCharacterSubgroup_iff`. Apply a nonzero
intertwiner to a vector with nonzero image and compare the two scalars. No
irreducibility of the source of the intertwiner is needed for this argument.

`centralIdeleCharacter_local_torsion` shows that the idelic character kills
every inserted local $n$-torsion element for $n>0$ under three hypotheses.

* At the selected finite places the pullback kills the roots of unity of
  order dividing $n$. The comparison just proved lets one read this from
  the scalar character of each given local component. The change between
  completion models preserves the torsion condition.
* At every other finite place there is a nonzero integral-subgroup fixed
  vector. The valuation of a root of unity and that of its inverse are
  both at most one, so its scalar matrix fixes this vector.
* At infinity there is a nonzero vector fixed by the standard maximal
  compact. A torsion scalar belongs to this compact by the norm-one
  condition at each real and complex factor. Evaluate the fixed function
  at a point where it is nonzero and use the central character formula.

`centralIdeleCharacter_positive_of_splitCentre` uses the same evaluation
argument for positive real ideles under split-center triviality. These are
the local and positive scalar conditions used in extending the idelic
character to the center of the covering group.

# Finite local inclusions for the division group over the totally real field

Let $F/E$ be the extension of number fields, $A$ the division algebra and
$w$ a finite place above $v$. Write $G_d$ and $G_e$ for the groups of units
of $A$ over $F$ and $E$, and $r$ for `divisionRealBaseAdelicEquiv`.
The map `divisionRealBaseInclusion` inserts a point of $G_d(F_w)$ adelically,
applies $r$, and projects to $G_e(E_v)$. Its components at places $u$ over
$v$ are the original ones by `divisionRealBaseFactors_atPlace`.

The theorem `ofPlace_divisionRealBaseInclusion` identifies the result of
inserting this local point at $v$ with the original adelic insertion at $w$
followed by $r$. The component at $v$ agrees by construction. Above every
other finite place the factors are trivial since a place has only one
restriction. The infinite component is trivial by
`infinite_divisionRealBaseAdelicEquiv` and the infinite place projections.

## Charts and origin

For the quadratic CM setting of the Harris datum, these are the coordinate
identities needed to use one local occurrence over $F$ in an action regrouped
over $E$. The charts are derived from `nonsplitDivisionFactor` and
`splitFactorContinuousEquiv` by first expressing points as units.

* At a nonsplit place `divisionRealBaseNonsplitChart` projects to the unique
  CM factor. Its inverse is `divisionRealBaseInclusion` since projection
  recovers the inserted point.
* At a split place choose a place $w$ above $v$, a chart $b:G_d(F_w)\simeq B$
  of topological groups and the identification $c:G_d(F_{w'})\simeq G_d(F_w)$
  from `divisionLocalInvolutionContinuous`. The chart
  `divisionRealBaseSplitChart` sends $(x,y)$ to $(b(x),b(c(y)))$ indexed by
  `Fin 2`. The first inclusion `exchangeFirst` is the inclusion at $w$ after
  $b^{-1}$ by the two component formulas and the distinctness of $w,w'$.
  The twist acts by `finRotate 2` in this chart since
  `splitFactorContinuousEquiv_twist` gives $(c(y),c^{-1}(x))$ before applying
  the coordinate identifications.

# Finite tests on common Lie grades at all fixed positions

`TameCommonFacets.tests` takes a function on the common grade at a fixed position
and a rational depth. It returns the pair of functions obtained by reduction
on the corresponding lattices and extension by zero elsewhere. Each member
of the pair determines the original function, since each reduction map is
surjective. The two injectivity lemmas evaluate at a lift of an arbitrary
grade element. The range equalities `left_range` and `right_range` follow
from Lie descent alone, so these tests also apply at fixed positions where
some root values have denominator divisible by the residue characteristic.

For a given common model the geometric comparisons use the theorems
`fixedGeometry` and `pullback`. The following equalities of pairs of functions
express the facet changes of Waldspurger, *Endoscopie et changement de
caractéristique*, §§2.1–2.4 and 2.10.

* `tests_closure` works for any fixed position and depth in the closure of
  the original cell. Retain the coordinates with unchanged cuts and set
  the others to zero. Evaluate the old finite test on this projection only
  if the coordinates at decreased cuts vanish, and give value zero otherwise.
  Apply `ClosureAt.test_eq` on each side.
* `upper_tests` uses the rank and prime bounds to choose one endpoint grid
  for all admissible starting positions and depths. The endpoint given by
  `fixedGeometry` lies in the closure, so `tests_closure` applies even when
  the upper depth is only a supremum in the starting cell.
* `nearby_tests` uses a common positive step smaller than any prescribed
  positive rational bound. An old vector of cocharacter weight two gives a
  whole coset by adding the strictly higher weights. Its indicator at the
  original position gives the same pair of functions as the singleton
  indicator of the projected vector after raising the depth by twice the
  step. The proof uses `TameCommonFacets.nearby` with the two geometric theorems
  and applies `MoveAt.test_eq` to both fields.

`Restricts.tests` identifies restriction by the two subgroup differentials
with precomposition of the finite test by zero extension of grades.
`Embeds.tests` also allows an inverse adjoint move on each side. In each
case the corresponding lattice pullback identities prove the equality of
functions pointwise.

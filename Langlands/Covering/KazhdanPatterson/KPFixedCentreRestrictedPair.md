# Compatible units of restricted test pairs

`KPTraceCoverData.HasRestrictedPair` requires two restricted test families.
On the ordinary side the local characters are obtained from the character
of the norm-one centre attached to the idele class character $\chi$. On
the cover they are restrictions of the specified character $\Omega$ of the
full adelic centre. This condition concerns the factors and their central
characters. Orbital matching is a separate condition.

`HasRestrictedPair.outsideUnits` proves that for compatible characters, with
$\chi$ trivial on the positive real ideles, the two families form tame unit
pairs outside a common finite set. This gives the unit hypothesis for the
isolation of the trace.

* `IsKPRestrictedTest.eventually_unit` extracts the central level condition
  from the restricted product definition. The factors take value one on the
  level and any point of nonzero value can be moved into it by a central
  element.
* `linearRestriction_scalar` identifies the ordinary restriction on a scalar
  with the idele character evaluated at the corresponding single-place idele.
  This uses `kpTrace_linear_restriction`, including its cancellation of the
  split factor. `coverRestriction_local` identifies the covered restriction
  through `traceLocalEquiv_embedding`.
* `HasRestrictedPair.unitPair` converts the two level conditions to spherical
  coset formulas using central equivariance, the scalar parametrization of
  the linear centre, and the local equivalence for the lifted level. The
  finite-place coefficient and scalar-power identities follow from character
  compatibility.
* Finally `eventually_trivialOnTameCentre` supplies the remaining condition
  on the covered centre at almost every finite place. Intersecting the three
  cofinite conditions gives the asserted finite set of exceptions.

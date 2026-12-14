# Stable chart matching at a rational unitary point

`chartDiagonalUnitaryPoint` is the point of the local unitary group with
underlying unit $1\otimes a$ for a rational unitary element $a$ of the
division algebra. The unitary equation follows by scalar extension.

`isChartOrbitalMatch_diagonal` takes a regular such $a$, two spherical
functions satisfying `UnitaryStableMatching` and right invariant ambient
Haar measures with both levels of volume one. It proves the unsigned
chart sum identity at the diagonal point. The proof verifies the
hypotheses of `isChartOrbitalMatch_of_signed` as follows.

* The minimal polynomial over the rationals of an element of a finite
  division algebra is irreducible and hence separable. Its scalar extension
  kills the extended element by functoriality of polynomial evaluation,
  and therefore kills left multiplication by that element. The squarefree
  annihilator criterion proves semisimplicity.
* `charpoly_chartEquiv_divisionRationalLocalPoint` identifies each chart
  characteristic polynomial with the image of the reduced characteristic
  polynomial. Its separability gives chart regularity.
* Regard $a$ as a similitude with multiplier one. Its centralizer algebra
  is commutative by `commute_of_commute_regular`. Applying
  `commute_of_testUnit_diagonal` and `hasCommutativeModel_diagonal` gives
  commutativity on the tests and the commutative reference model.

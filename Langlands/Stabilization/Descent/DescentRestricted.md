# Restricting the descent calculation to the locus of VII.3.7

This is a conditional reduction of the comparison in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2–4,
pp. 789–790, using the support lemma VII.3.7, p. 794. The four tests are
the stronger level condition, ellipticity, realization at every place
and the two restrictions on the character taken together.

`DescentRestricted.OnLocus` asks for the chamber, torus, finiteness,
geometric, arithmetic and local data of the descent calculation only for
nonexceptional parameters satisfying all four tests. The choices may
depend on the parameter. For each class in the fibre and each test
function, the nonstandard presentations must lie below the ambient
simply connected dimension. Support data, root comparison and exclusion
of particular inner occurrences are separate hypotheses.

`DescentRestrictedStatement` takes the indicated support, descent and
triangularity results as premises. On every good inner parameter the
recursive stable coefficient equals `DescentReciprocal.value`, is stable
and vanishes if a test fails. On every good parameter the endoscopic
coefficient equals the separate reciprocal expansion and vanishes if a
test fails. Its identification with the invariant coefficient requires
the parameter to be nonexceptional.

The criterion for the original `VII33Statement` is that at every inner
parameter passing the tests, either the order of the Galois-fixed
component group is one or the recursive stable coefficient vanishes.
The criterion compares the positive component factor used in the
auxiliary distribution on p. 789 with the reciprocal in the calculation
of VII.5.8–9, pp. 827–833, and VII.8, pp. 916–922. It is a derived
equivalence. It neither changes the auxiliary distribution nor asserts
the condition universally.

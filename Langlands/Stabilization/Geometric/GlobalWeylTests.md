# Measured tests on global Weyl classes

`IdentityFamily.WeylTests` specifies arithmetic tests for the comparison at one added finite place. It quantifies over a cofinite set of places for each identity case. At every such place, whenever the original and auxiliary levels are ready, it uses one original Weyl action, one comparison of global data with flags and one normalization. The blocks attached to those positions must give spanning `familyTests`. On each original Weyl class `Measurements` uses the arithmetic row and the enumeration already present in the comparison.

## From extensions to classes

`Enumeration.Profiles` compares each enumerated extension $e$ with the representative of its class for a fixed endoscopic element. On both entries it uses depth one greater than the dimension of the target at $e$. Thus the number of profile comparisons per element is bounded by the size of the extension list.

`WeylData.generators_iff` proves that these tests are equivalent to the generator tests for the action constructed from the global datum. In the forward direction the action and the orbit quotient assign the same class to every entry. `match_class` therefore compares an entry to its representative, and `matches_iff_profile` gives the equality at the specified depth. Conversely, the profile test relates each extension to its representative in `Matching.largest`. A matrix moving one mark to another gives an element of the quotient carrying the first to the second, so their representatives coincide. Symmetry and transitivity give matching along every such move. The whole stabilizer projects onto each extension group, so this suffices for the generator condition.

## From measured rows to comparison

`Measurements.orbit` uses the given comparisons of ordinary transfer and orbital integrals and the normalization by `iLevi`. On flags the test concerns only the selected extension. At a proper Levi it can use any profile depth greater than the first dimension, since `byProfile` is itself a matching. `arithmeticFlag_largest` carries this test to the largest matching. The two centre identifications come from `atFlag` and `leviCentre` in the same normalization that supplies the global orders.

`orbits_of_weyl` recovers the arithmetic orbit tests, using the place equality of the identity case for the level. `InductiveData.simultaneous_of_weyl` applies `simultaneous_of_orbits` to these tests at each induction bound. It yields a unique solution of the coefficient system and both unipotent and elliptic comparison for every setting on any solution. It assumes the system inputs, inductive data, conjugacy measure, induced measure and interpolation statements, and the indicated tests. The construction does not establish the existence of global lists, compatible blocks or the required measurements for an arbitrary group.

This is a derived application of the changes of summation in Arthur, *On the transfer of distributions: weighted orbital integrals*, proof of Lemma 9.2, (9.14), pp. 91–94, and the recursion in *A stable trace formula I*, §8, (8.1)–(8.2), pp. 104–106. It provides a sufficient hypothesis for the added-place argument in the geometric comparison of *A stable trace formula III*, §§1–2 and §9, pp. 128–131.

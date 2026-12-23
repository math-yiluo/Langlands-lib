# Support of inflated tests on toral orbits

`Chart.Realizes.inflate` pulls a function on a finite grade back to its Lie
lattice and extends by zero. It uses the leading image equality at any fixed
position and rational depth. `TameCommonFacets.tests_eq_inflate` identifies
both components of the paired test with these functions by definition.

## Depth comparisons

The orbit is the set of rational vectors geometrically conjugate to a
specified tame toral vector. The depth comparisons are the two strict
cases in Waldspurger, *Endoscopie et changement de caractéristique*,
Lemma 3.3, expressed here as statements about test functions.

* If any character of the toral vector has valuation below the cut,
  `inflate_zero` gives vanishing on the orbit under the prime and rank
  bounds and chart normalization. It applies `Chart.OnOrbit.test_zero`
  with `orbitDepth`, which rules out membership in the lattice.
  `TameCommonFacets.tests_zero` applies this argument in each field at any
  fixed position. The two witnesses for the strict inequality can differ.
* If every character has valuation strictly above the cut, `inflate_congr`
  uses `Compact.NilpotentSupport`. Two grade functions agreeing on the
  nilpotent cone give equal values everywhere on this orbit. Inside the
  lattice the common value follows by nilpotence of the reduction. Outside,
  both functions vanish.

For a given `TameCommonFacets` and an admissible pair, `grading` chooses a
single graded realization from `CommonModel.graded`. Evaluation on roots
supplies the denominator hypothesis. `grading_left` and `grading_right`
extract its two nilpotent support properties. `grading_split` extracts the
split comparison if the first chart torus contains a maximal split torus.
Consequently `tests_congr` uses one condition on the common grade for both
fields. It compares the two choices of functions within each field and
makes no identification of geometric orbits across fields.

## From a nilpotent class to a nearby test

`nearby_nilpotent` combines the finite-field step of §§2.9–2.10 with
`nearby_tests`. It assumes `GradedNilpotentRaisingStatement`, the prime and
rank bounds and `Chart.MaxApartment` on the first side. Applying
`Grading.Split.raises` gives a common residual conjugation and a direction
in which the conjugated class has weight two. Surjectivity of both full
reductions lifts the conjugation to two compact elements. Multiplication
by the initial conjugating element shows that every point of the translate
by higher weights lies in the original residual orbit. For any positive
rational bound on the step size, `nearby_tests` gives a smaller positive
tame step for which the indicator of that translate and the projected
singleton have exactly the same two inflations. The lifts and direction
are chosen before the bound on the step size.

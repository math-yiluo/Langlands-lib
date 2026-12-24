# The integral Lie lattice and the origin of a test chart

The characteristic functions in the introduction to Waldspurger,
*Changement de caractéristique et intégrales orbitales pondérées*, and
the graded lattices of *Endoscopie et changement de caractéristique*,
§§2.1–2.3, motivate the following specialization of reduction. The orbit
criterion uses the lower-depth obstruction of the latter work, Lemma 3.3.

Fix an integral local Levi datum, a primitive test pinning of its ambient
group and a word expansion of this pinning. Assume `WaldspurgerGood` and
the corresponding rank bound.

* `TestPinning.geometric_orbit_integral_iff` says that the geometric
  adjoint orbit of the vector with chart coordinates $(X,0)$ meets the
  geometric model lattice precisely when every $X(\chi)$ is integral.
  Indeed `TestPinning.mem_iff_of_integral` identifies that lattice with
  the geometric bound at position and depth zero. Apply `orbitDepth` to
  any conjugate satisfying this bound. Conversely, the identity conjugator
  works when the toral coordinates are integral. This equivalence concerns
  conjugation over the separable closure.
* Suppose the chart realizes a transport $t$. Its root shifts vanish by
  `testLatticeStatement`, so the origin at depth zero is admissible.
  For any rational chart coordinates $f$, `TestPinning.integralReduction`
  takes a vector of the **given rational model lattice** to `t.grade 0 0`.
  It uses the equality of this lattice with `f.lattice 0 0` and the
  leading coefficient map. Surjectivity follows from `reduce_surjective`
  and the range theorem `Chart.Realizes.leading_range`. By additivity and
  `reduce_zero_iff`, two integral vectors have the same reduction precisely
  when their difference belongs to `f.strict 0 0`.
* `TestPinning.inflate_integral_iff` characterizes the finite test giving
  the integral indicator. The constant one function works by `test_indicator`.
  Evaluating any other solution on a lift of each grade element proves
  uniqueness. Consequently, for two such charts in `TameCommonFacets`,
  `TameCommonFacets.integral_tests_iff` shows that either component of a
  paired inflation is the integral indicator if and only if the other is.

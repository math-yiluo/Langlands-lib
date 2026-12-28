# The model measure, torus measure and unit test

These are the measure and test function comparisons used to pass from the
rational Lie lattice to the geometric Lie scheme.

* `automorphism` uses the intrinsic description of `torusPositive` over a
  nonarchimedean local field. A topological group automorphism preserves
  convergence of the successive residue-prime powers to one in both
  directions. The positive subgroup is open and compact by
  `torusPositive_properties`. The pushforward of a Haar measure therefore
  agrees with it on a compact set with nonempty interior. Haar uniqueness
  gives equality on the entire group.
* `model` sends `RationalLie.groupHaar` along the topological isomorphism
  `GaloisPoint.rationalFixedHomeomorph`. The inverse image of the fixed
  integral subgroup is the original model subgroup by `mem_fixedIntegral`.
  Its mass is one, which characterizes `Ngo.lieGroupHaar`.
* `unit` assumes `Ngo.LieSectionCoordinatesStatement`. The extended vector
  in the geometric chart is the pullback of its rational section by
  `chart_extend`. The section unit test on such a pullback is the indicator
  of the integral sections by `lieUnitTest_apply`. The lattice clause of
  the coordinate hypothesis identifies this with the rational lattice test.

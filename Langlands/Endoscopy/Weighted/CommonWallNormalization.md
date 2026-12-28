# Normalization on the reduced covering Levi

For a fixed twist, this derived step connects the wall calculation in the normalization comparison of Mœglin–Waldspurger I.6.3 (13), p. 164, to the factor comparison in Waldspurger §5.4 (5)–(6), pp. 154–155.

`LeviData.reducedPinning` applies the restriction of an ambient pinning to the full torus square of the given matching. It retains the covering map and closed immersion of the matching. `reduced_relative` identifies the relative constant before and after restriction by the pinning reduction.

`WallCalibration` asks for this reduction and absolute wall presentations on the reduced matching and an unramified reference. Each has its own Weil group, coefficient action and invariant on second cohomology. There is a comparison of their restricted pairs of words with common coefficient group. In particular this requires transport of the trace, the pairing and the two frames. The reference also carries the unramified calculation.

`WallCalibration.relative` first passes to the reduced matching. Comparison on the restricted pairs and normalization of the reference give relative constant one. Consequently `scalar` computes the multiplier as the inverse target extension value times the source extension value at the initial pair, independently of the class and transporter. `one_iff` characterizes multiplier one by equality of these values.

`normalized` applies this criterion to the class comparison under equality of the lifts, extension of the character and neutral conjugacy. The arguments are the class and orbit member of the given refinement. The character is evaluated on its transporter and the Lie factor uses that same orbit member. This implication does not supply the wall presentations, their comparison, or equality of the lifts.

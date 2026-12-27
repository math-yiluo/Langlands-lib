# Exceptional reflections for the signed cup

This module applies the two exceptional tests derived in `AdjacentCornerPeriod` to `RootSigns.Exponential.Duality.cup` for the normalization comparison of Mœglin–Waldspurger I.6.3 (13). It derives the auxiliary evaluations in both tests from the formula for that cup.

On the left, a geometric cochain with unit auxiliary part pairs through the original evaluation. A cochain supported at a single auxiliary coordinate pairs by the inverse scalar character of the period at that coordinate, since every other factor is one. `inverseCharacter` assigns the trivial character off the period subgroup to provide a function on all logarithms. Only its restriction to periods enters the calculation. Given the two evaluation laws for simple coroots on the original complex, `cornerEvaluation` therefore supplies all three evaluations on the enlarged complex. `cube` applies the dual positive test using the product exponential and fixed logarithms of cubes.

On the right, an original period paired with a geometric point sees only its base. A period supported at a single auxiliary coordinate gives the inverse scalar character at that coordinate. `cornerExp` takes the exponential data on a negative block from the original exponential and the scalar map. `period` now needs the original evaluation of the first-coroot period, since the second coroot cancels in the norm calculation of `AdjacentCornerPeriod`.

The hypotheses still include the indicated slice actions, the adjusted positive support, the negative corner value, and the relevant regularity, surjectivity or square-root hypotheses. The results give descent tests in these coordinates.

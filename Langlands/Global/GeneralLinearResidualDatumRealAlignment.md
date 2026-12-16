# Alignment at a real interval base

This construction implements the integer segment comparison of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §§III.2–III.3, pp. 656–657, using the pair counts of `GeneralLinearResidualIntervalAlignedChart`.

Take the floor of the real top height of each interval as its integer reference top. `realPairs` retains increasing pairs of interval indices with the same label whose tops have equal fractional parts. `mem_alignedPairs_realPairs` proves that for each integer `n` the selected pairs of slots are precisely the pairs from increasing, equally labelled intervals whose real parts differ by `n`. The assertion holds at every imaginary translate. The proof uses the fact that adding an integer commutes with taking the floor.

`realPairs_pole_bounds` uses `alignedPoleOrder_eq` to show that nonzero excess of difference-one pairs over equality pairs requires a centre difference between one and half the sum of the lengths, inclusive. With a singleton on the left, `realPairs_singleton_pole_iff` identifies the unique possible difference as half the sum of lengths. `IsAdmissibleCentre.no_pole` gives zero excess everywhere if the prefix gap threshold bounds all lengths and the tail diameter threshold is at most one. These conclusions describe the clearing products. They do not assert that an operator has any poles.

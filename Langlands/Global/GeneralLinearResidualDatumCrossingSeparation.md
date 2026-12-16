# Separation inherited by the shorter charts

`SeparatedModHalf` means that twice the real difference of any two distinct
centres under consideration is never an integer. In particular, distinct
centres with pairwise distances less than one half satisfy it. When it holds
on all the intervals, the real slots are distinct. Indeed the slot offsets
are half-integers, and the offsets within one interval decrease strictly.

For a singleton move, assume this separation on the stationary intervals.
At a crossing, every slot is a half-integer translate of a stationary
interval centre. For the moving singleton this follows by setting the
crossing factor to zero in `singletonLineFactor_eq_mul_sub`. All stationary
intervals have the same real displacement by the direction condition. If
two slots have real parts differing by a half-integer, they must therefore
come from the same stationary interval, so their imaginary parts agree.

`SingletonMove.separatedModHalf_crossing` applies this observation to the
first slots of the new intervals. Choose a point of the shorter chart with
distinct imaginary centres by `ae_separated_centres`, then use the parameter
identity in `IsCrossingChart`. A half-integer difference between two real
centres forces the two intervals to coincide. The argument works for any
ordering of the shorter chart.

`HasBlockStrip.shift_separated` combines this separation with the labelled
shift `HasBlockStrip.shift`, the integrability result
`HasBlockStrip.integrable_weightedResidue` and finite summation under the
integral. It gives a sum of separate Weyl integrals for each crossing under
the analytic strip hypotheses and separation of the stationary centres.

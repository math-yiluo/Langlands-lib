# Interval descent and the datum pairing

This module derives a sufficient condition for `HasHigherDatumContourExpansion`
from the descending induction of Mœglin–Waldspurger (1989), §III.6,
pp. 659–664. Its starting point is the translated block sum on an arbitrarily
regular real plane. The conclusion concerns the averaged datum pairing, with
the common-class restriction for terms supported on a single interval.

`centredBlockSpan` for \(k\) intervals is the complex span of grouped block
entries at zero on rank-compatible charts with \(k\) intervals. Each
unweighted coefficient restricted to the plane must be measurable and
polynomially bounded in the imaginary coordinates. Different terms may use
different assignments of slots. For smooth compactly supported profiles,
`integrable_weightedPlaneKernel` gives absolute integrability after the
profile weights are restored. Thus `groupedPlanePairing_zero_mem` puts the
generators in the interval Gram span whenever the required condition holds
if \(k=1\). The inclusion extends to their span by linearity.

`sourceLabels` records the rank and cuspidal isomorphism class of every
original block. `HasIntervalDescent` asks for entries with the local
`HasIntervalStep` identities for these labels, an assigned initial value,
and terminal entries in `centredBlockSpan` for the length of each final
list. If the final list has just one interval, its expanded label multiset
consists of copies of one label. Since the multiset contains every source
label, `eq_of_single_interval_list` gives equality of all of them.
`HasIntervalDescent.mem` applies `intervalAverage_descent` and sums the
resulting Gram span inclusions with their factorial weights.

`HasHigherDatumContourExpansion.of_intervalDescent` requires such a descent
on arbitrarily regular planes, with coefficients agreeing almost everywhere
on the starting plane with the initial Levi averages. The weighted kernel
identity and `groupedPlanePairing_eq_sum` identify the starting entry with
the initial sum under its integrability hypothesis. The conclusion follows
from `HasHigherDatumContourExpansion.of_initialPlanes`. Construction of the
local identities and the terminal coefficient estimates for the actual
intertwining families is an assumption of this reduction.

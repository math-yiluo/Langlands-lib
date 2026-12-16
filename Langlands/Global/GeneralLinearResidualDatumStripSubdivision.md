# Subdividing a singleton shift at isolated crossings

For the segment deformation in Mœglin–Waldspurger (1989), §III.6,
p. 660, the alignments relevant to clearing poles can change along the
segment. This module derives a version of the contour identity from local
strip estimates. It assumes those estimates and the specified list of
crossings.

`crossingTime` is the real part of the line pole at zero transverse height.
By `singletonLinePole_re` it equals
\(((m_h+1)/2-(x_j-x_h))/c\) at every transverse height. For nonzero speed,
equality of two such times makes twice the centre difference an integer.
Hence `SeparatedModHalf` on the crossed indices gives injectivity.

`HasIsolatedBlockCrossing` requires a `SingletonMove` with the given base,
unit direction, moving index and speed, with aligned crossing set exactly
\(\{h\}\), identical labels on paired intervals, and `HasBlockStrip`.
The strip restricts to smaller walls still bracketing the root. With datum
labels and separation modulo half-integers among the stationary intervals,
`exists_chart` gives a labelled shorter chart with the same separation on
all its intervals.

For a smooth compactly supported profile, `jump` uses `HasBlockStrip.shift`
on an arbitrarily small such strip. Its sum has one term. Both the resulting
chart and any prescribed crossing chart give the same integral by
`IsCrossingChart.groupedEntry_eq`. The jump is the grouped entry of the
block sum of the transverse residues, multiplied by
\(2\pi\sqrt{m_j m_h/(m_j+m_h)}\).

`blockEntryAt_shift_of_isolated` adds these jumps over a finite set with
distinct times strictly between the endpoints. It uses
`blockEntryAt_eq_of_locally_regular` on subintervals free of crossings.
The elementary lemma `eq_add_sum_of_isolated_jumps` inducts by removing the
least time, taking the two walls before the next time or the right endpoint,
and applying induction from the upper wall. No value of the grouped entry at
a crossing is used. The shift works with any prescribed crossing charts and
does not require a common clearing denominator for the full segment.

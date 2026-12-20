# A permutation criterion for shifting a joined pair

`AllowsPairShift L w j h` gives two conditions for a term of the
singleton jump at $j<h$.

* No inversion ends at $j$ or starts at $h$.
* Every inversion $(a,l)$ with $L(a)=L(l)$ starts at $a\ge j$.
  If $a=j$, then $l\le h$.

The first condition ensures `InInversionCone` for `doubleOffsets j h`,
the centred vector with $1/2$ at $j$, $-1/2$ at $h$ and zero elsewhere.
Every other gap is strictly below one, so `AllowsPairShift.centred` gives
`InInversionResidueRegion` there.

For the other endpoint, `AllowsPairShift.crossing` takes an isolated
dominant wall at $(j,h)$ with tail gaps below one. Strict decrease gives
the cone inequalities. For a different equal-label inversion starting at
$j$, the second condition forces $l<h$ and the gap is strictly smaller
than the gap of one at $(j,h)$. For those starting later the tail bound
applies.

## Interpreting the two endpoints

On a chart with one interval of length two and all others singletons,
assume the labels are constant on each interval. At an isolated dominant
wall the two slots of the double interval have gap one, so strict order
and uniqueness of the equal-label wall identify them with $j,h$.
`HeightIntervalChart.realSlots_zero_of_wall` computes the real vector at
zero centre by reading the two offsets from the slot equivalence. This
extends the calculation for extreme slots in
`GeneralLinearResidualDatumOuterGeometry`.

`tail_gap_of_crossingChart` proves the required small tail gaps on a
singleton crossing chart. `crossingParameter_re_gap` at the origin
identifies the real slots with the moving centre at the crossing time.
Raising $j$ leaves the differences between later slots unchanged. The
initial cluster has diameter bounded by $1/2$ by `IsSingletonSegment`.

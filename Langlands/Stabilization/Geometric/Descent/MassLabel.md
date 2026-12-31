# Class sums on the extended distribution basis

`MeasuredOrbit.MassLabel` gives sufficient data to evaluate the rational
inner sums of James Arthur, *A stable trace formula II. Global descent*,
(1.4), pp. 12–13, and (2.8), p. 25, at a label \(e\) of the extended
basis. The data consist of admissibility, equality of realized row masses
within each simultaneous class of nonzero weight over the semisimple image,
a measured presentation on every fibre admitting a bounded lift, and a
finite support expansion of the invariant coefficient at \(e\) into class
masses. `LabelData.massLabel` derives these data from the corresponding
projection hypotheses.

Under unipotent raw projection, `massLabel_iff` replaces the presentation
and expansion requirements by a cover at the canonical semisimple orbit
and `LiftSum` for each orbital representative of \(e\). The cover changes
labels by retaining the rational class and reindexing its bounded lift.
At an orbital label the equivalence for `MassData` applies. When \(e\)
has no orbital representative the class condition has no rows to test.
Elliptic support of the invariant coefficient then gives the zero
expansion.

`MassLabel.values` sums the class masses along the fibres of semisimple
projection. It has finite support and vanishes on fibres without bounded
lifts. It is identically zero at nonelliptic labels, since a nonzero
weight would supply an elliptic representative of the label.

For an arbitrary presentation of a fibre, `eq_value` identifies this sum
with the invariant inner value. At an orbital label this follows by
relabeling the measured orbit and using `MassData.eq_value`. Otherwise
the transport argument with equality of masses constructs rows at the
presentation's orbital label. Every nonzero transported coefficient
would force \(e\) to be orbital, so all the terms vanish.

For a noncentral semisimple image, strict dimension decrease and comparison
on smaller unipotent cases identify the endoscopic inner value with the
same sum. `componentSum_iff` expresses both values using the normalized
component sums of `MeasuredComponentSum`. This identification assumes
the descendant level and dimension statements and unipotent raw
projection. `selection_iff` characterizes all selections by their values
on fibres admitting bounded lifts. Under the bounded lift condition for
nonzero outer weights, `sum_of_eq` gives the invariant rational sum for
any function with those values.

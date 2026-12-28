# Regular stable classes as tuples of local projections

The stable products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, motivate indexing the local sums by their distinct sets
of ordinary projections. For a finite set \(V\) containing the
infinite places, `StableProjection` at \(v\) is the range of the
projection of global regular stable classes to these finite sets.
The definition only uses projections that occur.

`Joint` asks whether one point in the central height domain has, at
each place, a coordinate in one of the indicated ordinary projections.
`projectionEquiv` identifies regular stable classes with precisely
the tuples satisfying `Joint`. Its inverse has the prescribed local
projections. Moreover `Joint.in_domain` shows that once one choice
works, every choice of points from the prescribed sets satisfies the
height condition.

To prove this, replace one coordinate of a member of a stable class
by a stably related point belonging to an ordinary orbit. The resulting
tuple remains in the domain by `domain_across`, including when its
component changes. Ordinary assembly and completeness place the
replacement in the same stable class. Thus two sets of ordinary
projections with a common point agree.

For a tuple satisfying `Joint`, choose a global extension of each
local label. By `joint_iff` the extensions satisfy `MeetsHeight`.
The ordinary classes with the prescribed projections form a finite
nonempty set by ordinary assembly and injectivity of projection.
Regularity and relatedness hold coordinate by coordinate, and the
replacement argument gives completeness. Each projection of this
stable class has a common point with the prescribed set, hence agrees
with it. The class is unique by determination from its projections.
Finally, any two choices of points from the prescribed sets are
stably related at every place, which proves the assertion about all
choices by the same height comparison.

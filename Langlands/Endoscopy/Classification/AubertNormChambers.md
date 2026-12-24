# Rational rows in Levi chambers

`PinnedChambers` and `CentralRay` express the two geometric inputs to
`PrincipalData.ChambersOver` at one translation depth. They are derived
from `LocalPrincipalNormIncidence`, `LocalPrincipalNormRows` and
`LocalPrincipalNormFamily`. Both use the field of definition of the norm
datum, including when the matrices are over an extension.

For `PinnedChambers` the ambient sets are inverse images of the embedded
rational parts of geometric Levi chambers. The chambers on the ordinary
side have disjoint entry conditions, and entry on the two pinned tori
agrees after taking the union over ordinary labels.
`PinnedChambers.incidence` applies `NormRowsStatement` to each row of the
saturated set. This identifies a strongly regular norm class even for a row
with empty source list. `NormIncidenceStatement` then gives the required
single label or absence of entry.

`CentralRay` records central maps, a parameter and one scalar giving the
two translations and the factor value for one step. At depth $k$ it
requires measured motion at the $k$-th power of the scalar and the
root and pairing comparison on the given chambers.
`CentralRay.deforms` applies `NormFamilyStatement` there. Both central
maps preserve powers. The character in `FactorLineStatement` shows that
the factor value at that scalar power is the $k$-th power of its one-step
value. These implications assume the stated norm and factor results and
do not assert existence of the chambers or measured motion.

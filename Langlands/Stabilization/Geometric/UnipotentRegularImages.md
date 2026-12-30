# Transfer to a fixed ambient regular row

Arthur, *A stable trace formula I*, §1, defines the normalized orbital
integral on p. 17 and the ordinary and stable measure ratios in (1.4) on
p. 19 and (1.6) on p. 21. The regular transfer factors occur in §4,
(4.4) on p. 62. The transfer sum over rational classes for a fixed
regular endoscopic class appears at the foot of p. 64, before the basis
conversion on p. 65. The Levi comparison in §10, pp. 139–140, motivates
comparing such sums at the original places. This module computes the
labels and orbital values used by `RegularOrbit.TransferRow.Alignment`
from a fixed ambient matching matrix.

`OrbitMap` lifts points matching one row to points matching a fixed
ambient row. It assumes preservation and reflection of rational conjugacy
and coverage up to rational conjugacy. It requires no lift away from the
matching locus. The identity gives `OrbitMap.refl`.

Choose an ambient representative conjugate to each lift. `eq_iff` uses
uniqueness on the ambient transversal to identify equality of the
resulting labels with rational conjugacy in the source. `onto` uses
coverage of the ambient classes. Labels are optional so the map is
defined even for an empty ambient row. The extra label has zero
coefficient.

`alignment` transports the pointwise factor comparison from the lifts to
the chosen representatives by conjugacy invariance. `orbital_label`
does the same for normalized ordinary orbital integrals. `joint_label`
uses the joint conjugacy theorem on the tuple of representatives, keeping
the test at infinity intact. The existence of a lift with the stated
orbit properties and the factor comparison remain inputs to this
construction.

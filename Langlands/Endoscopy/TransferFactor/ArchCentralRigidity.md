# Detecting cancellation from one orbital integral

This is a converse to `ArchCentral.Coordinates.matchesTranslates`. It uses
the weighted comparison in `ArchCentralConorm`, the topology on rational
character logarithms and the proper map in `SpecialOrbitalStatement`.

Assume `PureMatching` for the fixed coordinates and tails, the special
measure and special orbital statements, connected reductivity, the
quasi-semisimplicity and split regularity conditions on the twist and the
source test condition. Then `Coordinates.matchesTranslates_iff` gives the
following alternative. Simultaneous unweighted comparison holds exactly
when at least one of these conditions holds.

* The product \(a\) of the local multipliers is trivial on the positive
  twisted split centre.
* For every translate \(x\) and every linked triple, point and target
  orbital datum, the source orbital integral \(b(x)\) vanishes.

In particular, one nonzero value at any translate suffices to detect
cancellation. The quantifier over target orbital data is retained even in
the vanishing condition, since the comparison only tests a link when such
a datum is present.

## Proof

`continuous_centreExp` uses the ambient logarithmic chart
`isLogChart_centreLog`. The coordinates of the inverse twisted logarithm
in that chart are evaluations of a fixed-space vector on rational
characters. They are continuous by the topology of pointwise convergence.
The positive twisted split centre is thus the continuous image of a
connected real vector space.

`special_translate` proves that \(b\) is continuous with compact support,
giving `specialOrbitalFunction` as a compactly supported continuous map.
The inverse image of the closed support of the test function under
\((x,t)\mapsto x\,\mathrm{endpoint}(t)\) is compact by properness. Its
projection to the orbit space bounds the integration domain independently
of \(x\). The sign and pairing weights are continuous. The continuous
parametric integral theorem on this compact domain gives continuity, and
the projection to the split centre bounds the support of \(b\).

The two comparisons imply \(a(x)b(x)=b(x)\). Near any point with nonzero
\(b(x)\), cancellation in \(\mathbb C\) puts an open neighbourhood in the
kernel of \(a\). This subgroup is open and closed, hence the whole
connected centre. `trivial_of_fixing` proves this step without assuming
continuity of \(a\). Conversely either alternative removes the scalar
from the weighted equality.

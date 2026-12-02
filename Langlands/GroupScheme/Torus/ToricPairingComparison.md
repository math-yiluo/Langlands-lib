# Fibre comparisons along a split torus

A line bundle on the square of a smooth integral group over an algebraically
closed field is given with a frame on the second-unit axis. An isomorphism between
its pullbacks by multiplication in either coordinate induces a comparison
between fibres at the unit of the first factor. The comparison for a torsion
parameter agrees with that for the unit when the second coordinate comes
from torsion in a split torus.

The proof uses an affine open containing the two parameters and mapping into
an affine neighbourhood of the unit under multiplication. On each product
of the torus with one of these opens, the bundle has a frame by the
rigidification at the torus unit. In these frames the comparison is a global
unit. Its ratio for the two torus points is independent of the parameter by
`ToricLineBundleChart.unit_ratio_independent`. The pullback frames cancel
along the equal source and target coordinates, giving the fibre comparison.
This implements the torus calculation of SGA 7 I, Exposé IX, §2.4 a) using
only the two multiplication pullbacks of the bundle.

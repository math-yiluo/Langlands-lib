# Matrix coordinates and Haar traces for Lefschetz functions

`ComplexGroupLefschetzComparisonStatement` compares the exponential-chart
and matrix formulations on \(GL_n(\mathbb C)\). It assumes that the group
embedding of the real reductive structure is the identity on the units and
that its Cartan anti-involution is the conjugate transpose.

The maximal compact subgroup then equals the unitary subgroup. A compactly
supported function smooth in the exponential charts admits a smooth extension
in the real matrix entries, so it is an `IsTestFunction`. A finitely generated
span of its two-sided compact translates gives the finite-dimensional span
in `IsBiFinite`. Any Haar measure on \(GL_n(\mathbb C)\) lifts to a Haar measure
on the full subgroup with the same integrated twisted trace.

These are comparisons of realizations used to apply the general Lefschetz
function theorem of Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*,
Math. Ann. 291 (1991), Proposition 12, to the conjugate-transpose setting of
Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), §3.2. The comparisons follow
from the Cartan fixed subgroup condition, the local inverse of the matrix
exponential, finite-dimensional linear algebra, and transport of measure
along the equivalence with the full subgroup.

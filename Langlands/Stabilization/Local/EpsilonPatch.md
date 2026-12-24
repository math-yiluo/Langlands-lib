# Patching the local representatives of the defect

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.4.4, p. 977, pass from local orbital representatives to
an almost compact class with prescribed behavior at infinity.
`EpsilonPatchStatement` isolates that step and uniqueness on the regular
locus. The Levi chart fixes the Haar coordinates and the compact and
almost compact orbital quotients.

`Parameters` gives the continuous semisimple invariant in group coordinates
on the twisted space, its values `p` on the regular orbits, and a locally
constant height on the parameter space `Y` inducing the regular heights.
The fibre condition says that the orbital integral at `i` only uses the
restriction of the test function to the fibre over `p i`. These properties
of the invariant are hypotheses. Zero-dimensionality of `Y` supplies clopen
neighborhoods.

`PatchStatement` treats a fixed input test function. Write `D` for the
resulting linear functional on distributions, `V` for the regular indices
used for comparison, and `E` for the equisingular parameters. The span of
orbital evaluations over `V` must be supported over `E`. Assume that near
each class, on distributions supported over `E`, a compact class represents
`D`. Assume also that off a compact set of parameters an almost compact
class `x` represents `D` on `V`. In the application the local classes come
from VIII.4.4(2), and `x` comes from the link formulas as explained in
`WeightedDifference`. Under `Weighted.OrdinaryShalikaLaws`, a single compact
correction `c` suffices for `x + ofCompact c` to represent `D` throughout
`V`. This statement uses only the neighborhood description in those laws.

`DetectionStatement` assumes instead that the regular locus detects each
local compact test quotient in the sense of `OrbitalGerm.Detects`. Under
`SimultaneousTransfer.QuotientStatement` two almost compact classes agreeing
at all indices of `V` are equal. This gives uniqueness of the resulting
almost compact class. Extension of the equality to arbitrary geometric
distributions requires a separate lifting argument.

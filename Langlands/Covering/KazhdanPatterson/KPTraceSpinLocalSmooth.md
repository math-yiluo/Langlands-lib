# Local smooth formulas for spin tests

`SmoothOnRealCover p f` asks that near each point of the covering group,
$f$ be a smooth function of the entries of the projected matrix. The
function on matrices is defined on the entire matrix space and may vary
from one neighborhood to another.

When $p$ is a local homeomorphism, a sufficient criterion is smoothness
along continuous local lifts of smooth matrix maps, tested at each point
with the matrix space as parameter space. Indeed, one can use the inverse
of a local chart for the projection to matrix entries. A smooth bump
equal to one near the chosen point and supported in the chart extends the
local formula to all matrices.

On the positive determinant component of a spin cover, the lifted rotation
is continuous by the embedding of the compact spin subgroup. Its projected
entries are smooth by smoothness of the orthogonal polar factor. The smooth
trace theorem applies, while on the open complement the coefficient is
zero. `RealSpinCover.smoothOnRealCover_test` combines this with smoothness
of the radial cutoff after complexification of the matrix entries.

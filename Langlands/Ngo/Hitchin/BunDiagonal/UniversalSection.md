# Universal section on an affine base

Let $X$ be a proper smooth curve over a field $k$, let $T$ be affine over
$k$, and let $Y$ be affine and locally of finite presentation over $T\times_k X$.
`universal_section` constructs a scheme $I$ affine and locally of finite
presentation over $T$ with a section over $I$ whose pullbacks give a bijection
on every affine test over $T$.

Choose the finite cover by irreducible affine opens of $X$. Properness gives
separatedness, so the pairwise intersections are affine. The composite
$Y\to X$ is affine since $T$ is affine. Apply `Charts.uniform_bound` to this
composite to obtain the finite spaces of allowed curve coordinates for each
function on each chart. Use `ChartRing.Overlaps.universal_matching` for these
spaces and glue the resulting universal tuple by `Test.assemble`. The scheme
$I$ is the spectrum over $T$ of the resulting finitely presented algebra.

`Test.specialize` computes the coordinates of the pullback of a section from
this spectrum. Two parameter maps giving the same section therefore coincide
on the universal tuple. The uniqueness property of the parameter algebra and
the affine target criterion give equality of the maps. Conversely, for any
section over an affine test, `Grid.projection` realizes every linear probe
of its chart coordinates as a projection to which the bounds apply. Its
coordinates agree on overlaps, so the classification property gives an algebra
map. The associated scheme map pulls back the universal section to the given
one by equality on chart coordinates.

# Imaginary determinant twists of a covering Levi

`KPTraceCoverData.CoverBlockTwist` specifies a proper Levi shape, discrete
blocks with the same coefficient character as the ambient cover, local tame
lines on their covers, and standard generation at the chosen uniformizer.
The lines may be specified independently of the discrete realizations.
The parameter space is a real normed space $E$ with a nonzero linear map
$L$ to the hyperplane $\sum_i d_i x_i=0$, where $d_i$ is the block rank.
For $q>1$ put $z_i(t)=\exp(-\mathrm{i}\log(q)L(t)_i)$.

`CoverBlockTwist.spectrum` is the multiset union of the block parameters
scaled by $z_i(t)^n$ on block $i$. `interval` rewrites these powers as phases
for the map $nL$. The degree is positive, so this is again a nonzero map to
the hyperplane. The criterion `IsKPIntervalTwist.of_blocks` now applies with
interval lengths one and widths $d_i$.

`Generates` asks for an admissible smooth model generating the Hilbert action
by the closed span of images of intertwiners. The model has a one-dimensional
fixed space and a genuine central character. Its line survives under an
intertwiner to normalized induction of a genuine metaplectic tensor product
of the $z_i(t)$-twisted block lines.

For a continuous unitary action satisfying this condition, under
`KPMezoAssumptionOne` and a topological field identification of completions,
`Generates.scalar` gives the standard scalar on the fixed vectors. The
witness gives an induced line for the smooth model's own parameter, taken
with the same Haar measure as the test. By `KPTameLeviTwist` its Euler
polynomial is the product of the scaled block factors. Injectivity identifies
that parameter with `spectrum`, retaining multiplicities. The spherical
corner character computes the action on the smooth line, and the density
argument in `KPGeneratedHeckeAction` passes it to the Hilbert action.

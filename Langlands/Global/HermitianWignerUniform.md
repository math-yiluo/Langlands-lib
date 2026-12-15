# Uniform bounds on families of Hermitian Wigner tests

`HasFramePhaseBounds S` requires a single linear growth estimate in the two
real phase coordinates and a common compact bound for the images of every
compact set in the two finite coordinates. The bounds apply to forward
images. `frameWignerBlock b σ a S` collects all permutations of Wigner tests
that act covariantly with some member of `S`.

These conditions arise from applying `HasWignerDecay.transport` to the
inverse phase permutations. For a fixed test, covariance identifies each
transformed Wigner magnitude at a phase point with the original magnitude
at the inverse image. The forward bounds therefore yield uniform Wigner
decay on the block. `frameTestDecay_of_wigner` passes back to the tests
using `HasWignerDecay.original`, continuous division by two in the finite
coordinates, and `frameFourier_inversion`.

The auxiliary parameter topology `blockTopology` declares the block open
with its indiscrete topology and isolates every point of the complement.
One open set covering any point of a nonempty block covers the entire block,
so the block is compact. This gives a locally compact parameter space.
For a simple algebra and an invertible level, `HasFramePhaseBounds.local_bound`
uses `hasTestDecay_iff_frameBox` to obtain a single box majorant on the
block. At isolated points it uses the individual box bound. This proves
local domination on the entire permutation space without a continuity
assumption on multiplication of permutations.

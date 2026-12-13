# Projection from Cartier series to full Witt covectors

Let $p$ be prime, let $R$ be a commutative ring of characteristic $p$, and
let $x$ be a series in `Langlands.DieudonneCovectors.CartierSeries.C p R`
with `hx : Projectable x`. In particular its constant coefficient is one,
and coefficients at sufficiently small strictly positive exponents belong
to a common nilpotent ideal. `Projectable.project hx` is a full Witt covector
over $R$. This construction derives the projection from `ArtinHasseSupport`
and `CartierSeriesGrid` using the finite windows of `FullWittCovector`.

Use the canonical map $\mathbb Z_p\to\mathbb F_p\to R$ to interpret the
Artin–Hasse series. For each $i$, the entry labelled $-i$ is the eventual
value of the coordinate at $p^{N-i}$ in the series sampled on the grid of
step $1/p^N$. Stabilization gives this value. The samples, padded by zeros
beyond $N$, share a single nilpotent tail bound, since for large $i$ all
positive exponents through $1/p^i$ are small and `coord_mem` applies. The
same bound holds for the eventual values.

`project_mul` identifies multiplication with addition. For a fixed output
index, the common nilpotent tail bound reduces every sufficiently long sum
window of the samples to one fixed length. On that window the samples
eventually coincide with the entries of the projections. Truncating the
ordinary Witt vectors at length $N+1$ identifies them with the windows of
the samples. The ordinary projection takes products to sums, and
`eventually_coord_mul` permits multiplication before sampling. The unit
therefore projects to zero.

`project_map_coeff` proves naturality for ring maps between rings of
characteristic $p$ by passing the ordinary coordinate formula through a
common sufficiently fine grid. For algebras over a perfect field of
characteristic $p$, `project_map` gives this identity for algebra maps and
`project_frobenius` gives compatibility with coefficient Frobenius.

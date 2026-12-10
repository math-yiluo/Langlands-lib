# Smooth torus continuation on the Kazhdan–Patterson cover

This module reads the split torus parts of the smooth Bernstein–Lapid
statement at one covering: the adelic Kazhdan–Patterson cover of
\(\mathrm{GL}_r(\mathbb A_K)\) of degree \(n\) over a number field \(K\).

## Declarations

- `Langlands.KazhdanPatterson.KPCoverSmoothTorusStatement.{u}` is the
  proposition `CoverSmoothTorusFor.{u, u} K G E π σ` (module
  `Langlands.Covering.CentralCoverPerCoveringStatements`) for the
  Kazhdan–Patterson datum. It quantifies over the data of
  `KPCoverEisensteinInstanceStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`) in the same
  order: the number field `K`, the degree `n` with a primitive `n`-th root of
  unity in `K`, the rank parameter `r`, the twist `c`, the local Steinberg
  cocycle data `hc ρ J hJ s hs`, the Hilbert symbol compatibility `hcoeff`,
  the injectivity `hTor`, the local topologies, `hOpen` and `hπ`. It omits the
  genuine character `ε` and the Haar measure, which `CoverSmoothTorusFor` does
  not use. The covering datum is
  - `G = kpLinearScheme K r`;
  - `E` the cover `D.cocycle.Extension` of the adelic cocycle datum
    `D = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, with its adelic
    topology `D.adelicTopology`, a topological group by
    `D.adelic_isTopologicalGroup hOpen`;
  - `π = kpCoverProjection D`;
  - `σ = kpCoverRationalLift D σ₀` for the splitting
    `σ₀ = kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` of
    \(\mathrm{GL}_r(K)\).

  `CoverSmoothTorusFor` is the conjunction of
  `CoverSmoothEisensteinSeriesTorusFor` and `CoverSmoothIntertwiningTorusFor`.
  Fix a parabolic with split torus Levi and an inducing character of the
  torus preimage, and take the smooth sections of all finite levels. Their
  Eisenstein series continue meromorphically with one domain of holomorphy.
  The intertwining operators to a Weyl-conjugate parabolic, with the
  conjugate character, continue meromorphically and satisfy the functional
  equation. The singularities of both lie along root hyperplanes. These are
  Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), for split torus
  inducing data.
- `Langlands.KazhdanPatterson.kpCoverSmoothTorus_of_cover` proves
  `CoverSmoothEisensteinTheoremStatement.{u, u} → KPCoverSmoothTorusStatement.{u}`.

This file states `KPCoverSmoothTorusStatement` and does not prove it.

## Proof of `kpCoverSmoothTorus_of_cover`

`coverSmoothEisensteinTheoremStatement_iff_forall` turns the statement over
all finite central coverings into the per-covering statement
`CoverSmoothEisensteinTheoremStatementFor` for every finite central covering
with a rational lift. It is applied to the Kazhdan–Patterson datum. Then
`isFiniteCentralCovering_kpCoverProjection` (module
`KPCoverFiniteCentralCovering`, from `hOpen` and `hπ`) shows that the cover
is a finite central covering. `isRationalLift_kpCoverRationalLift` with
`kpNumberFieldAdelicProjection_rationalLift` shows that `σ` is a rational
lift. The second conjunct of the per-covering statement is
`CoverSmoothTorusFor`.

## Sources

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
Theorem 2.3 (1), (3), (4) and (6). For the cover, its projection and the
splitting over \(\mathrm{GL}_r(K)\) see Kazhdan–Patterson, *Metaplectic
forms*, §II.1, pp. 107–111.

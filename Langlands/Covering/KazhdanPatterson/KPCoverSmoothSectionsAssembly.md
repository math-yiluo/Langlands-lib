# Assembly of the smooth Bernstein–Lapid statement on the Kazhdan–Patterson cover

This module reduces `KPCoverSmoothSectionsStatement` (module
`Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance`) to inputs
about finite central coverings and about the Kazhdan–Patterson cover. That
statement is Bernstein–Lapid, Theorem 2.3 (1), (3), (4) and (6), for the
Borel Eisenstein series of the adelic Kazhdan–Patterson cover of
\(\mathrm{GL}_r(\mathbb A_K)\) of degree \(n\) over a number field \(K\), on
all smooth sections of finite level. The inputs are:

- `CoverEisensteinTheoremStatement.{u, u}` (module
  `Langlands.Covering.CentralCoverEisensteinStatements`), the
  \(K_\infty\)-finite Bernstein–Lapid theorem on all finite central coverings;
- `KPCoverSmoothFixedLevelStatement.{u}`, defined here, the fixed-level parts
  of the smooth statement at the Kazhdan–Patterson cover;
- `KPCoverTorusCommonDomainStatement.{u}` (module
  `Langlands.Covering.KazhdanPatterson.KPCoverTorusCommonDomain`), the common
  domain of holomorphy for the split torus data at the Kazhdan–Patterson
  cover.

This file proves none of the inputs.

## Declarations

All declarations are in the namespace `Langlands.KazhdanPatterson`.

- `KPCoverSmoothFixedLevelStatement.{u}` is the conjunction of
  `CoverSmoothFixedLevelFor.{u, u} K G E π σ` and
  `CoverSmoothIntertwiningFrechetFixedLevelFor.{u, u} K G E π σ` (module
  `Langlands.Covering.CentralCoverPerCoveringStatements`) at the
  Kazhdan–Patterson datum. It quantifies over the same data, in the same order,
  as `KPCoverSmoothTorusStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPCoverSmoothTorus`): the number field
  `K`, the degree `n` with a primitive `n`-th root of unity in `K`, the rank
  parameter `r`, the twist `c`, the local Steinberg cocycle data
  `hc ρ J hJ s hs`, the Hilbert symbol compatibility `hcoeff`, the injectivity
  `hTor`, the local topologies, `hOpen` and `hπ`. The covering datum is
  - `G = kpLinearScheme K r`;
  - `E = D.cocycle.Extension` for the adelic cocycle datum
    `D = kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`, with the adelic
    topology `D.adelicTopology`, a topological group by
    `D.adelic_isTopologicalGroup hOpen`;
  - `π = kpCoverProjection D`;
  - `σ = kpCoverRationalLift D σ₀` for the splitting
    `σ₀ = kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor` of
    \(\mathrm{GL}_r(K)\).

  `CoverSmoothFixedLevelFor` asserts the meromorphic continuation of the
  Eisenstein series and of the intertwining operators on the smooth sections
  of one finite level annihilated by one ideal of finite codimension, with the
  functional equation and singularities along root hyperplanes.
  `CoverSmoothIntertwiningFrechetFixedLevelFor` asserts that, for the same
  fixed-level data, the continuation of the intertwining operators has one
  domain for all these sections, takes values in the corresponding sections for
  the second parabolic, and is locally meromorphic as a Fréchet-valued function
  of each section.
- `kpCoverSmoothFixedLevel_of_cover` proves
  `CoverSmoothFixedLevelStatement.{u, u} →
  CoverSmoothIntertwiningFrechetFixedLevelStatement.{u, u} →
  KPCoverSmoothFixedLevelStatement.{u}`: the fixed-level statements on all
  finite central coverings with a rational lift give the fixed-level parts at
  the Kazhdan–Patterson cover.
- `kpCoverSmoothTorus_of_parts` proves
  `CoverEisensteinTheoremStatement.{u, u} → KPCoverSmoothFixedLevelStatement.{u} →
  KPCoverTorusCommonDomainStatement.{u} → KPCoverSmoothTorusStatement.{u}`.
- `KPCoverSmoothSectionsAssemblyStatement.{u}` is the proposition
  `CoverEisensteinTheoremStatement.{u, u} → KPCoverSmoothFixedLevelStatement.{u} →
  KPCoverTorusCommonDomainStatement.{u} → KPCoverSmoothSectionsStatement.{u}`,
  and `kpCoverSmoothSectionsAssembly` proves it.
- `kpCoverSmoothSections_of_inputs` proves `KPCoverSmoothSectionsStatement.{u}`
  from `CoverEisensteinTheoremStatement.{u, u}`,
  `CoverTorusConstantTermCriterionStatement.{u, u}` (module
  `Langlands.Covering.CentralCoverTorusIntertwiningSingularities`),
  `KPCoverTorusIntertwiningSingularitiesStatement.{u}`,
  `CoverSmoothFixedLevelStatement.{u, u}` and
  `CoverSmoothIntertwiningFrechetFixedLevelStatement.{u, u}`.

## Proofs

`kpCoverSmoothFixedLevel_of_cover` applies the two statements on all finite
central coverings to the Kazhdan–Patterson datum. The cover is a finite
central covering by `isFiniteCentralCovering_kpCoverProjection` (from `hOpen`
and `hπ`), and `σ` is a rational lift by `isRationalLift_kpCoverRationalLift`
with `kpNumberFieldAdelicProjection_rationalLift`.

`kpCoverSmoothTorus_of_parts` applies the per-covering reduction
`coverSmoothTorusReduction : CoverSmoothTorusReductionStatement.{u, v}`
(module `Langlands.Covering.CentralCoverTorusReduction`) to the
Kazhdan–Patterson datum, with the same two facts about the cover and its
lift. The reduction takes the \(K_\infty\)-finite theorem, the two fixed-level
parts, which come from `KPCoverSmoothFixedLevelStatement`, and the common
domain, which `KPCoverTorusCommonDomainStatement` gives at the same datum.
Its conclusion `CoverSmoothTorusFor` at the datum is
`KPCoverSmoothTorusStatement` by definition.

`kpCoverSmoothSectionsAssembly` composes three results:
`kpCoverEisensteinInstance_of_cover` (module
`KPCoverEisensteinInstanceReduction`) gives
`KPCoverEisensteinInstanceStatement` from the \(K_\infty\)-finite theorem,
`kpCoverSmoothTorus_of_parts` gives `KPCoverSmoothTorusStatement`, and
`kpCoverSmoothSections_of_torus` (module `KPCoverSmoothSectionsReduction`)
combines the two into `KPCoverSmoothSectionsStatement`.

`kpCoverSmoothSections_of_inputs` obtains the common domain from
`kpCoverTorusCommonDomainReduction` (module `KPCoverTorusCommonDomain`) and
the fixed-level parts from `kpCoverSmoothFixedLevel_of_cover`, then applies
`kpCoverSmoothSectionsAssembly`.

## Sources

Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
Theorem 2.3 (1), (3), (4) and (6), and the Fréchet form of meromorphy in the
corollary of §8.6. For the cover, its projection and the splitting over
\(\mathrm{GL}_r(K)\) see Kazhdan–Patterson, *Metaplectic forms*, §II.1,
pp. 107–111.

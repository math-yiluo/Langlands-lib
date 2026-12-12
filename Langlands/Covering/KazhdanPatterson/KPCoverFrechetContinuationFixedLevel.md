# Fréchet continuation of the Kazhdan–Patterson Eisenstein series from the fixed-level part at its cover

The module `Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationFixedLevel` proves, in
the namespace `Langlands.KazhdanPatterson`,

`kpCoverFrechetContinuationFixedLevelReduction :
KPCoverFrechetContinuationFixedLevelReductionStatement.{u, w}`,

the reduction of `KPCoverFrechetContinuationStatement` (module
`Langlands.Covering.KazhdanPatterson.KPEisensteinLocalRegularizationInputs`) to the fixed-level
part of the smooth Eisenstein statement for one covering,
`Langlands.Covering.CentralCover.CoverSmoothEisensteinSeriesFixedLevelFor` (module
`Langlands.Covering.CentralCoverPerCoveringStatements`), needed only at the Kazhdan–Patterson
covers. The module does not prove the hypothesis.

## Declarations

- `KPCoverFrechetContinuationFixedLevelReductionStatement`: the implication. Its hypothesis
  says: for every number field `K` with `CompactSpace (AdeleQuotient K)`, every `n`, `r`,
  every finite commutative group `A` with `a ^ n = 1` for all `a`, all cocycle data `D` with
  local topologies satisfying `hOpen` (the lifted levels are open at almost all places) and
  `hπ` (the local projections are local homeomorphisms), and every splitting
  `σ : GL_r(K) →* D.cocycle.Extension` over the adelic projection, the proposition
  `CoverSmoothEisensteinSeriesFixedLevelFor.{u, max u w} K (kpLinearScheme K r)
  D.cocycle.Extension (kpCoverProjection D) (kpCoverRationalLift D σ)` holds, the cover carrying
  the adelic topology `D.adelicTopology`. These are exactly the data of
  `KPCoverFrechetContinuationStatement` that determine the cover and its rational lift. The
  conclusion is `KPCoverFrechetContinuationStatement.{u, w}`. The implication is derived
  content: an implication between two Library statements, whose mathematical source is the
  specialization of Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*,
  Theorem 2.3 (1) and the Corollary of §8.6 (in the smooth, covered form of the fixed-level
  proposition), to the standard Borel subgroup of `GL_r` on the Kazhdan–Patterson cover.
- `kpCoverFrechetContinuationFixedLevelReduction`: its proof, described below.
- `kpCoverFrechetContinuationReduction_of_fixedLevelReduction :
  KPCoverFrechetContinuationReductionStatement.{u, w}`: the reduction from
  `CoverSmoothEisensteinSeriesStatement` (module
  `Langlands.Covering.KazhdanPatterson.KPCoverFrechetContinuationReduction`) follows from the
  per-covering one. Given the statement over all finite central coverings, read it at the
  covering `kpCoverProjection D`, a finite central covering by
  `isFiniteCentralCovering_kpCoverProjection`, with the rational lift
  `kpCoverRationalLift D σ` (`isRationalLift_kpCoverRationalLift`) and the data of the
  fixed-level proposition. Its first conjunct is the conclusion of that proposition.

## Proof of the reduction

The proof follows that of `kpCoverFrechetContinuation_of_coverSmoothEisensteinSeries` (see
`KPCoverFrechetContinuationReduction.md`), with the hypothesis read at the cover of the given
data. Fix the data of `KPCoverFrechetContinuationStatement`: cocycle data `D`, the rational lift
`σ`, the characters `ε`, `ω` with exponent `l`, a continuation `Eis` meromorphic in `ν` on `U`
at every point of the cover and equal to the Eisenstein series of the flat family when
`l + Re ν` is dominant, a section `f ∈ 𝓕₀(ω)`, and the matrix embedding `rho` and atlas data
`hsmooth`, `hcalc`.

1. **The section space.** By `isCoverSmoothAutomorphicFunctionOn_kpEisensteinSections`, `f` is
   right invariant under a finite-level subgroup `L₀` and annihilated by an ideal `J` of finite
   codimension of the archimedean enveloping centre. The subgroup
   `L = L₀ ⊓ π⁻¹(standardCompactPoints K r)` is of finite level by
   `isFiniteLevelSubgroup_inf_comap_standardCompactPoints` and lies in the preimage of the
   compact subgroup, so `f` lies in `coverSmoothSectionsAtLevel` at level `L` and ideal `J`.
2. **Specialization.** Apply the hypothesis to `K`, `n`, `r`, `A`, `D`, `σ` of the data, then
   the fixed-level proposition to `G = kpLinearScheme K r`, the standard Borel subgroup of the
   standard parabolic family `family K r` at `kpBorelIndex K r` with its root presentation,
   split component and maximal split diagonal torus (`kpBorelSplitComponent_isSplitTorus`,
   `kpBorelDiagonal_isSplitTorus`), the unipotent lift `kpStandardBorelUnipotentLift`
   (`isUnipotentLift_kpStandardBorelUnipotentLift`), the maximal compact subgroup
   `standardCompactPoints K r` with its Iwasawa decomposition (`isIwasawaCompact_p_blockIndex`,
   `standardCompactPoints_isMaximalCompact`), and to `L` and `J`. Its continuation part gives a
   continuation `E'` and one holomorphy domain `Dom` in the character parameter space of the
   Borel subgroup: `λ ↦ E' f λ g` is meromorphic in linear coordinates on `Dom` for every `g`,
   equals the scheme Eisenstein series for sufficiently regular `λ`, and near every point of
   every linear chart it is a meromorphic function with values in one space
   `UniformGrowthFrechetSpace` of fixed exponent and finite level.
3. **Diagonal coordinates.** Put `E₁ ν = E' f (e ν)` for `e = kpBorelParameterEquiv K r`. The
   Fréchet part, read in the chart `e`, is `IsKPFrechetMeromorphic … E₁ (fun _ => True)`, and
   `ν ↦ E₁ ν g` is meromorphic on `e⁻¹(Dom)` for every `g`.
4. **Agreement with `Eis`.** By `isKPEisensteinContinuation_iff_character`, `E₁` continues the
   Kazhdan–Patterson Eisenstein series of the flat family through `f`; so does
   `ν ↦ Eis ν f`, with the threshold `1 + 2 ∑ₖ |l k|`
   (`isKPEisensteinDominant_of_isKPRegularParameter`). The identity theorem
   `IsKPEisensteinContinuation.eqOn` gives `E₁ = Eis · f` on `e⁻¹(Dom) ∩ U`, an open dense set.
5. **Conclusion.** `IsKPFrechetMeromorphic.congrOn` transfers the Fréchet form from `E₁` to
   `ν ↦ Eis ν f` along this set.

The hypothesis asks for the fixed-level proposition for every parabolic subgroup of `GL_r` with
its data, every maximal compact subgroup with an Iwasawa decomposition and every closed matrix
embedding; the proof uses it at the standard Borel subgroup, at `standardCompactPoints K r` and
at the embedding `rho` of the conclusion. The split torus part of the smooth Eisenstein
statement does not enter.

## What a proof of the hypothesis needs

The hypothesis is the fixed-level proposition for the covers `kpCoverProjection D` of
`GL_r(𝔸_K)` attached to arbitrary cocycle data `D`. At an archimedean place `v` the local
extension `D.localCocycle v` is an arbitrary one allowed by the data, and no splitting over the
archimedean group may be assumed. A proof by archimedean holomorphic lifting, along the route
of the section 'What a proof of the fixed-level parts needs' of
`CentralCoverPerCoveringStatements.md`, needs for these covers the three inputs listed there,
which the printed sources do not supply for genuine coverings.

1. **Lifting for inducing data of finite length.** Bernstein–Krötz, *Smooth Fréchet
   globalizations of Harish-Chandra modules*, Theorem 11.6, constructs holomorphic Schwartz
   preimages for the compact-finite seed of Theorem 11.5, which assumes an irreducible
   unitarizable inducing Harish-Chandra module; the Library's form
   `HolomorphicSchwartzPreimagesStatement` assumes `IsAdmissibleUnitaryInducingData`
   accordingly. As a representation of the archimedean covering group, the space of sections of
   one finite level annihilated by one ideal of finite codimension is induced from a space of
   automorphic forms on the preimage of the diagonal torus in the cover, of a corresponding
   level and annihilated by an ideal of finite codimension. This inducing module has finite
   length and is in general neither irreducible nor
   unitarizable. A proof needs Theorem 11.6 for such inducing data on the archimedean covering
   group.
2. **The archimedean group as a real reductive group.** Bernstein–Krötz state Theorems
   11.5–11.7 for a linear real reductive group, and the Library states them
   (`HolomorphicSchwartzPreimagesStatement`, `HolomorphicFamilyLiftingStatement`) for a finite
   central cover of a group with a `RealReductiveGroup` structure, with a `ParabolicPair` and
   the compact picture of induction. A proof needs an identification of the archimedean part
   `∏_{v | ∞} GL_r(K_v)` of `GL_r(𝔸_K)`, and of its preimage in `D.cocycle.Extension` with the
   adelic topology of `D`, with such a group and such a cover, carrying the standard Borel
   subgroup, `standardCompactPoints K r` and the fixed-level sections to the parabolic pair, the
   maximal compact subgroup of the cover and the compact picture. For `GL_r` the realization by
   real matrices (a complex place through its realification) is stable under the transpose, so
   Mostow's theorem on self-adjoint groups is not needed for the group itself; the hypothesis
   quantifies over every closed matrix embedding `rho`, and the identification has to be
   carried through it. This module contains no such identification.
3. **The conditions of the route.** These are the holomorphic preimages for the transported
   action `Π_P(λ)` on the adelic fixed-level space of the cover and the continuity of the
   operators `Π_Q(μ)(F)` on the spaces `UniformGrowthFrechetSpace` of one level, locally
   uniformly in `μ` and in the Schwartz seminorms of `F`. For the Eisenstein series the section
   'Passage from archimedean holomorphic lifting' of `CentralCoverSmoothEisensteinStatements.md`
   adds the separation of the positive split central direction `A_G` (for `GL_r` the positive
   real scalars, which lift centrally to the cover), the comparison of the norm-one fixed-level
   quotient with finitely many quotients by arithmetic lattices of finite covolume, and a
   pole-clearing factor common to the whole inducing module.

This module states none of these inputs in Lean.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), pp.187–234, Theorem 2.3 (1), p.191, and the Corollary of §8.6, p.226.
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein-published`.
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  arXiv:0812.1684v3, Theorems 11.5–11.7 (Theorems 11.6–11.7 on pp.49–50, in arXiv
  pagination).
  `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`.

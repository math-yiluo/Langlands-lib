# Compatible sections of the finite Harris coefficient covers on contractible opens

The finite coefficient covers are the analytic spaces of the étale covers
`cmHarrisComplexCoefficientEtaleDiagram`. Its `i`-th cover is the finite cover of the
Shimura variety at the smaller level cut out by the kernel of the action on the `i`-th
finite coefficient module, the reduction of the stable lattice modulo `ℓ^i` (see Source). This
module works on an open `O` of the complex points `Xcl` of the level `U` and chooses
sections of all these covers over `O` compatibly.

The declarations take the parameters of `cmHarrisComplexCoefficientEtaleDiagram`: the
unitary data `D`, the charts `C`, the statement hypotheses of the Weil-level tower
(`preservation` through `htor`), the representability `q`, the complex uniformization `u`,
the small level `U`, the representation `ρ` over a number field `K`, the finite place `p`,
and the hypotheses `existence`, `geometry` and `hRigid` (existence and geometry of
relative dual schemes and coarse rigidity at the level `U`). The sections below also
require the open `O` to be a `ContractibleSpace`.

## The restricted covers

- `cmHarrisCoefficientOpenCoverDiagram O` is the diagram `ℕᵒᵖ ⥤ TopCat` of the products
  of the covers with `O`, i.e. their preimages of `O`. Its transition maps are induced by
  the original cover maps.
- `cmHarrisCoefficientOpenCoverProjection O` is the natural transformation from it to
  the constant diagram on `O`.

## Based lifts from the uniformization

A point `x` in the preimage `Up(O,j)` of the component open `cmHarrisCoefficientComponentOpen`
on the uniformization copy `j` gives:

- `cmHarrisCoefficientOpenBasePoint`, the point of `O` it represents through
  `CMHarrisComplexUniformization.baseChangedHomeomorph`;
- `cmHarrisCoefficientOpenBasedLift`, the point of the `i`-th restricted cover that
  corresponds, under `cmHarrisCoefficientOpenProductHomeomorph`, to the image of the
  same representative in the `i`-th fine quotient (`cmHarrisBettiCoefficientProjection`).

`cmHarrisCoefficientOpenBasedLift_proj` says that every such lift lies over the base
point. The proof uses `cmHarrisComplexCoefficientCoverHomeomorph_projection` and the
compatibility of the point tower projections with the level inclusions.
`cmHarrisCoefficientOpenBasedLift_map` says that the transition maps send the lift at
stage `i` to the lift at stage `i'`.

## Compatible sections

Each restricted cover is a covering map of `O`. This is
`productOpenProjection_isCoveringMap` applied to the simply transitive fibre action and
surjectivity of the classical torsor (`ArtinComparison.classicalAction_fibresSimplyTransitive`,
`ArtinComparison.classicalAction_surjective`). If `O` is contractible,
`exists_basedCoveringSection` gives at each stage a continuous section through the based
lift. `coveringSections` from `Langlands.Topology.CompatibleCoveringSections` fixes one
choice:

- `cmHarrisCoefficientOpenSection O j x i : C(O, (T(O)).obj i)`;
- `cmHarrisCoefficientOpenSection_proj`: it is a section of the projection;
- `cmHarrisCoefficientOpenSection_base`: it sends the base point to the based lift;
- `cmHarrisCoefficientOpenSection_map`: the transition maps carry the section at stage
  `i` to the section at stage `i'`. This follows from uniqueness of based lifts on the
  connected open `O` (`coveringSections_naturality`).

## Source

M. Harris and R. Taylor, *The geometry and cohomology of some simple Shimura varieties*,
2001, §III.2, printed pp. 94–96: for each `i`, the `i`-th torsion coefficient sheaf at a
level is constructed from the reduction `Λ/ℓ^iΛ` of a lattice `Λ` stable under the level
and a finite étale cover of the Shimura variety at a smaller level, through whose deck
group the action of the level on that reduction factors. The restricted covers, based lifts and
compatible sections of this module are derived from that construction with standard
covering-space theory; they are not stated in the source.

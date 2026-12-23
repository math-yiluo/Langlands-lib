# Full facet fixers are open and compact

`Langlands.Endoscopy.Weighted.Facet.fullFixerTopology` proves
`FixerTopologyStatement.{i,x,y,r,u}` of `FacetModelPieces` at arbitrary
universes. For every chart `C` over a nonarchimedean local field `F` and every
rational position $v$, the full fixer `C.fixer v` is open and compact in the
topology of rational points of the chart group. The proof uses no unproved
statement as a premise, and it holds in every characteristic of `F`.

## Proof

The theorem applies `fixerTopology_of_adjointEntryBoundedness` of the module
`Langlands.Endoscopy.Weighted.FacetFixerTopologyProof` to
`BruhatTits.RationalPoints.adjointEntryBoundedness` of the module
`Langlands.BruhatTits.RationalPoints.AdjointEntryBoundedness`, which proves
`AdjointEntryBoundednessStatement.{u}`.

So the route is the one described on the page of `FacetFixerTopologyProof`.

- **Openness** (`FixerTopology.isOpen_fixer`). The fixer is a subgroup, and
  it contains a neighbourhood of $1$: near $1$ the geometric adjoint action
  moves every vector of a split bound by an arbitrarily small amount in
  weighted coordinates. A subgroup that is a neighbourhood of $1$ is open.
- **Compactness** (`FixerTopology.isCompact_fixer`). Elements of the fixer
  have valuation height zero, so the fixer lies in the common norm kernel
  `Plancherel.rationalCommonNormKernel`. Their adjoint matrices in finite
  Lie coordinates have bounded entries
  (`FixerTopology.hasBoundedRationalEntries_fixer`), because the fixer
  preserves the split bounds in both directions. The chart group is
  connected reductive (`C.redG`), so `adjointEntryBoundedness` makes the
  fixer algebraically bounded. As an open subgroup, the fixer is closed. A
  closed, algebraically bounded set of
  rational points of an affine group of finite type over a nonarchimedean
  local field is compact (`localFieldAffineBoundedCompactness_proof`).

The hypotheses of `FixerTopologyStatement` on Waldspurger goodness, the rank,
normalization, realization and position are not used.

## Mathematical origin

Compactness of the stabilizer of a point of the building in the norm kernel
is part of Bruhat–Tits theory: compare Kaletha–Prasad, *Bruhat–Tits theory: a
new approach*, §2.2 for bounded subsets and compactness. Reductivity enters
through the finiteness of the adjoint representation modulo the centre
(Milne, *Algebraic Groups*, Proposition 14.23), as recorded on the page of
`AdjointEntryBoundedness`.

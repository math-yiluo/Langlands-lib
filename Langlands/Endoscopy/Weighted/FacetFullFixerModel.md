# Integral models for full chart fixers

`Chart.exists_fullFixerModel` constructs an integral model whose integral points
are exactly the subgroup `C.fixer v` from `FacetModelPieces`. It applies to any
position for a realized transport, under the word normalization and the prime
and rank bounds of `FacetSpecial`. Specialness enters only in
`Chart.Special.base`, which makes a classical choice of such a model and
packages it with the given proof of specialness and the equivalence between
integrality and fixing the position. No uniqueness is required.
The model is an `IntegralModel` in the sense of the Library. The
argument gives no smoothness assertion.

## Minimality among integral point groups

The key observation is that a single model can impose an arbitrary family of
integrality tests on an open bounded subgroup, provided each test comes from a
homomorphism to a group with a chosen model. Here is the argument for a group
$G$ over a nonarchimedean local field $F$ in the affine finite type setting of
`IntegralModel.exists_minimal_integralPoints`.

First, a bounded subgroup $J$ lies in the integral points of some model.
`exists_le_integralPoints_of_bounded` embeds $G$ as a closed subgroup of a
general linear group and uses `boundedSubgroupStableLattice`. The lattice is
preserved in both directions since $J$ is a group. Apply
`generalLinearLatticeIntegralModel` and take the schematic closure of $G$.
The equality of integral points with the preimage for this closure follows
from `integralModelSchematicClosure` and its integral point formula.

Choose a model $M$ containing $J$ in its integral point group $M_0$ with
$[M_0:J]$ minimal. This index is finite and positive since $J$ is open and
$M_0$ is compact by `isCompact_integralPoints_localField`. Suppose a
homomorphism $f:G\to H$ sends $J$ into the integral points $N_0$ of a model
$N$ of a separated group $H$. The graph is closed in $G\times H$.
`exists_integralPoints_graph` closes it in the product model, obtaining a
model of $G$ whose integral point group is $L_0=M_0\cap f^{-1}(N_0)$.
As $J\le L_0\le M_0$, multiplicativity gives

$$[M_0:J]=[L_0:J]\,[M_0:L_0].$$

Minimality forces $[M_0:L_0]=1$. Thus every such test holds on $M_0$.
This argument uses only the product and schematic closure operations and
index arithmetic. It requires no finiteness assumption on the set of tests.

## The tests for a chart

The fixer is open by `FixerTopology.isOpen_fixer`. Its height condition and
`FixerTopology.hasBoundedRationalEntries_fixer` give algebraic boundedness
by `BruhatTits.RationalPoints.adjointEntryBoundedness`. Take the minimal model
above. Its integral points already have zero valuation height by
`valuationHeight_eq_zero_of_mem_integralPoints` in `FacetHyperspecialFixer`.

For each rational depth, `Chart.exists_lattice_of_splitBound` makes the
additive subgroup of rational Lie vectors satisfying the split bound into an
integer-ring submodule. Nonnegative scalar valuation preserves the bound. The
submodule is a lattice by openness and compactness from `latticeTopology` and
`AdjointLattice.isLattice_of_isCompact_of_isOpen`.
`Chart.exists_integralPoints_of_lieLattice` takes its image in the finite
coordinates of the adjoint representation. The general linear lattice model
in those coordinates tests preservation of the original lattice in both
directions, by `Lie.adjointRepresentation_affineAction`.

`FixesRational.fixesRational` identifies fixing the position with zero height
and preservation of all these rational lattices. Every test therefore holds
on the fixer, hence on all integral points of the minimal model. The same
criterion gives the reverse inclusion. This is a derivation from the cited
Library results and the definition of `Chart.Base` in `FacetBase`.

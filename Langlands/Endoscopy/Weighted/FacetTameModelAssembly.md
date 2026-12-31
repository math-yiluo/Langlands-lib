# Assembly of the full compact reductions at tame root values

The theorem `Langlands.Endoscopy.Weighted.Facet.tameCommonModel` in
`Langlands.Endoscopy.Weighted.FacetTameModelAssembly` proves
`Langlands.Endoscopy.Weighted.Facet.TameCommonModelStatement` from
`FacetTameModel`. The key to comparing the two fields is to descend a single
geometric grading. Both full fixers then reduce onto the rational points of
the same fixed group.

## Mathematical content

`TameCommonModelStatement` asks, at a fixed position `v` of a transport table
`t` whose root values `v(a)` (for `a` in `R`) have denominators prime to the
residue characteristic, for a `CommonModel f b t v` of two charts `C` over `F`
and `E` over `F'` that are normalized by the same words and realize `t`.
We assume `WaldspurgerGood N (ringChar k)` and `Module.finrank ℤ D.X ≤ N`.
The model consists of a residual group `M`, full compact reductions `left : Compact f M` and
`right : Compact b M`, and a grading `L` of `M` with the nilpotent-support
conclusions on both sides and the split clause for the first chart. This is
the setting of Waldspurger, *Endoscopie et changement de caractéristique*,
§§2.2–2.3 and 2.6–2.7, where positions with denominators prime to `p` give
the fixed group and its reduction map. At such a position the full fixer of
each chart reduces onto the rational points of the fixed group of a cyclic
grading of a reductive group over the residue field.

### `tameCommonModel_of_pieces`

The proof uses `FixedGradeStatement`, `LiftGradeStatement` and
`FixerTopologyStatement` in both field universes `u` and `u'`, together with
`TameReductionStatement` (module `FacetModelPieces`).

For coordinates `f` of `C` the two descent statements give the two
inclusions between the range of the leading-term map `f.leading v d` and the
common grade `t.grade v d`, hence equality for every `d`. The same holds for `b`.
`FixerTopologyStatement` makes the full fixers `C.fixer v` and `E.fixer v`
open and compact. The tame reduction gives a residual group `M`, a grading
`L`, reductions `U : f.Reduction M` and `V : b.Reduction M`, nilpotent
leading terms for `L` on both charts and the split clause. The constructions
`Chart.Coordinates.Reduction.toCompact`, `toCompact_full` and
`toCompact_nilpotentSupport` (module `FacetModelPieces`) turn `U` and `V`
into full compact reductions with the nilpotent-support conclusions, which is
the required common model. This is the tame branch of `commonModel_of_pieces`
in `FacetModelPieces`. The tame reduction already provides both reductions
onto one residual group, with open kernels.

### `tameCommonModel_of_tameReduction`

Specializes the previous theorem with the Library's proofs `fixedGrade`
(module `FacetFixedGradeProof`), `liftGradeStatement` (module
`FacetLiftGradeProof`) and
`fixerTopology_of_adjointEntryBoundedness adjointEntryBoundedness` (modules
`FacetFixerTopologyProof` and
`Langlands.BruhatTits.RationalPoints.AdjointEntryBoundedness`), so that
`TameReductionStatement` is its only hypothesis.

### `tameCommonModel_of_named`

For compatibility conditions `K` and `K'` (`TameCompatibility`, module
`FacetModelTame`), a tame descent `TameDescentStatement K K'` and nilpotence
statements `TameNilpotentStatement K` and `TameNilpotentStatement K'` give
`TameReductionStatement` by `tameReduction_of_pieces`, hence
`TameCommonModelStatement`.

### `tameCommonModel_of_geometric`

This step uses `StandardGeometricGradingStatement`, `GeometricDescentStatement` and
`GeometricSplitStatement` in the field universe `u`, and
`GeometricReductionStatement` in both universes `u` and `u'` (module
`FacetTameDescentModel`). It also uses `ResidualLeadingInstabilityStatement`
in both universes and `FiniteFieldNilpotentDescentStatement` (module
`FacetNilpotentLeading`).

`tameDescent_of_geometric` (module `FacetTameDescentModel`) turns the
first five inputs into `TameDescentStatement geometricCompatibility
geometricCompatibility`. This gives a residual group `M` with reductions of both charts
onto it, and a grading `L` of `M` that descends a geometric grading of the
fixed position and satisfies the split clause. Here
`geometricCompatibility f U L` says that some words `w` normalize the chart
and `L` descends some `Γ : GeometricGrading t v w`. The module
`FacetNilpotentLeading` states its consumer `tameReduction_of_geometric` for
this same compatibility `geometricCompatibility`, so the descent is passed to
it directly. With residual leading instability on
both charts and finite-field nilpotent descent, `tameReduction_of_geometric`
yields `TameReductionStatement`, and `tameCommonModel_of_tameReduction`
yields `TameCommonModelStatement`. In Waldspurger's terms (§§2.2–2.3), the
descent supplies the fixed group of the cyclic grading as the residual group
of both full fixers. The instability and finite-field descent inputs supply
the nilpotent leading terms on both charts that `TameReductionStatement`
requires.

### `tameCommonModel`

The proof specializes `tameCommonModel_of_geometric`. For the first chart,
`standardGeometricGrading` from
`FacetStandardGeometricGradingProof` constructs a standard geometric grading
using the normalization by the words, the realized transport, the good
characteristic and rank bounds, and the position with tame root values.
`geometricDescent` from `FacetFrobeniusDescentProof` descends this grading
to the common residual model. Both results use the local field universe `u`.

The conclusion of `geometricReduction` from `FacetGeometricReductionProof`
holds for **every** grading descending the chosen standard geometric grading.
The same words normalize both charts and both charts realize the same
transport. We can therefore apply `geometricReduction` in universes `u` and
`u'` with the very same `Γ`, `M` and `L`. Each application gives a surjective
reduction with open kernel and equivariant leading terms.

For the split clause, suppose the first chart's torus contains a maximal
split torus. By `geometricInvariantTorus` from `FacetGeometricInvariantTorusProof`,
the identity component of the fixed group contains a split subtorus of rank
`Module.finrank ℤ t.invariantDirections`. The theorem also identifies the
weight-two and weight-at-least-three subspaces for its cocharacters on every
grade. By `geometricResidualSplitRank` from `FacetGeometricResidualSplitRankProof`,
the split rank of the identity component is at most the split rank of the
first chart group. The latter is bounded by the rank of the invariant
directions under the split hypothesis. `geometricSplitRank_of_residual`
from `FacetGeometricSplitRank` combines these inequalities. Thus the constructed
subtorus attains the split rank, and `geometricSplit_of_pieces` from
`FacetGeometricSplit` gives its maximality together with the weight comparisons.

For each chart, `residualLeadingInstability` from
`FacetResidualLeadingInstabilityProof` gives a contracting cocharacter over
the algebraic closure of the residue field for the leading term of an orbit
meeting the toral part at strictly greater depth. The first application uses
the local field universe `u`, the second `u'`. Both use
`finiteFieldNilpotentDescent` from `FiniteFieldNilpotentDescentProof` in
universe `r` to obtain contraction over the common residue field.

## Axioms

`tameCommonModel` depends only on `propext`, `Classical.choice` and `Quot.sound`.

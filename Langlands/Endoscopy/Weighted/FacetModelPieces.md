# Full fixers and common residual reductions

This module splits the requirements of `CommonModelStatement`
(`FacetModel`) into three parts that can be proved independently. The
first is the topology of a single full fixer. The second is a common
reduction of two full fixers onto one finite group. The third is that
reduction together with a reductive realization at positions with tame root
values. The module also proves the elementary group-theoretic facts used to
put these parts together, and the theorem `commonModel_of_pieces`, which
derives `CommonModelStatement` from the three parts and the two inclusions
of the descent range theorem of `FacetDescent`.

## The full fixer

`Chart.geometricAdjoint C` is the adjoint action of rational points on the
geometric Lie algebra over the separable closure. A rational point acts
through its coefficient point, transported along `Algebra.ofId`, and then
through `GroupScheme.adjoint`. This is the action in `Chart.Fixes`, and
`Chart.fixes_iff` restates `Chart.Fixes` with it.

`Chart.fixer C v` is the subgroup of rational points satisfying
`Chart.Fixes C v`. The proof that this set is a subgroup uses two facts.
First, `valuationHeight` is additive, as proved in `valuationHeight_mul`,
`valuationHeight_one` and `valuationHeight_inv`. It is minus the integer
valuation of the rational character values, and that valuation is the
monoid homomorphism `Plancherel.rationalCharacterValuation`. Second,
`Chart.geometricAdjoint` is a monoid homomorphism, so the equivalences
`splitBound (g X) ↔ splitBound X` compose under products. For inverses,
apply the equivalence for `g` to the vector `g⁻¹ X`.

`Chart.extend_smul` says that extension of scalars to the separable closure
intertwines the rational adjoint action of `RationalLie` with
`Chart.geometricAdjoint`. This is an instance of
`GroupScheme.adjoint_naturality` for `Algebra.ofId F (SeparableClosure F)`.
By `Chart.Coordinates.splitBound_iff` (`FacetFixer`), a rational vector lies
in `f.lattice v d` exactly when its extension satisfies the split bound at
depth `d`. Hence `Chart.Coordinates.smul_mem_lattice` holds: every element of
the full fixer preserves every coordinate lattice.

## Reductions in leading-term form

`Chart.Coordinates.Reduction f M` consists of a surjective homomorphism
from `Chart.fixer C v` onto the finite group `M.H`, with kernel open in the
rational points. It must be equivariant on leading terms: whenever
`Y = g • X` for lattice vectors at depth `d`, and both leading terms lie in
the common grade `t.grade v d`, the leading term of `Y` is the image of `g`
acting on the leading term of `X`. The condition involves no range equality
of the descent theorem, and it involves no compactness.

`Chart.Coordinates.NilpotentLeading f L` is the corresponding form of
`Compact.NilpotentSupport` (`FacetOrbitDepth`). Take a toral vector all of
whose valuations exceed `d`, and a lattice point at depth `d` on its
geometric orbit whose leading term lies in the common grade. Then that
leading term is nilpotent for the grading `L`.

## The three statements

All three statements take the hypotheses of `CommonModelStatement`: the
prime and rank bounds `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N`, normalization by common words, realization of
the transport, and the position condition. `FixerTopologyStatement` needs
only one chart.

- `FixerTopologyStatement`: the full fixer `Chart.fixer C v` is open and
  compact in `rationalPointTopology`. In Bruhat–Tits theory this says that
  the subgroup of valuation height zero fixing a point of the building is
  compact and open. It is open because it contains a Moy–Prasad congruence
  subgroup at the position. It is compact because it is bounded modulo the
  centre, and valuation height zero removes the split part of the centre.
  Compare the group schemes over the ring of integers in Waldspurger,
  *Endoscopie et changement de caractéristique*, §§2.3 and 2.7.
- `CommonReductionStatement`: take two charts over possibly different
  local fields that realize the same transport. Then there is a finite
  `Residual t v` with reductions of both full fixers onto it, in the sense
  of `Chart.Coordinates.Reduction`. In the source, the reductive quotients
  of the special fibres are identified with one group over the residue
  field. That group depends only on the descent data (op. cit., §§2.3,
  2.6–2.7). For the existence statement it is enough to take the image of
  either full fixer in the automorphisms of the common grades.
- `TameReductionStatement`: when every root value of the position has
  denominator prime to the residue characteristic, the residual group can
  be chosen with a `Residual.Grading` `L`. Both reductions exist,
  `Chart.Coordinates.NilpotentLeading` holds on both sides, and `L` satisfies
  `Grading.Split` when the first chart torus contains a maximal split torus
  over the first field. The split clause is the hypothesis of
  `CommonModel.graded` word for word. The residual group is then the group
  of rational points of the fixed group of the action `θ_v` of the tame
  inertia on the split group over the residue field. The graded pieces are
  the spaces `g_{v,r}` (op. cit., §§2.2, 2.6–2.7 and 2.9). The nilpotence
  condition is the toral-orbit form of Lemma 3.3 of the same paper.

These statements are derived from `CommonModelStatement`. Each is a
consequence of a common model, so none is stronger than the target. A
`CommonModel` gives a reduction of each full fixer, because its compact
subgroup equals the full fixer and its reduction maps are equivariant on
leading terms. Its nilpotent supports give `NilpotentLeading`, and
`FixerTopologyStatement` is its topology for the pair formed by a chart and
itself. Unlike the target, the statements leave out the topology of the
fixers, the descent range and lattice stability.

## Assembly

`Chart.Coordinates.Reduction.toCompact` turns a reduction into a `Compact`.
It needs the openness and compactness of the full fixer and the range
equalities `(f.leading v d).range = t.grade v d`. Its subgroup is the full
fixer, and its lattice stability is `Chart.Coordinates.smul_mem_lattice`.
For its equivariance, `f.reduce` is the leading term restricted to the
common grade, so the leading-term condition applies to `g • X` and `X`.
`toCompact_full` holds by definition of the fixer. `toCompact_nilpotentSupport`
converts `NilpotentLeading` to `Compact.NilpotentSupport`.

`commonModel_of_pieces` takes `FixedGradeStatement` and `LiftGradeStatement`
for both field universes. Their conclusions give the range equalities for
both coordinate systems. It also takes `FixerTopologyStatement` for both
universes, `CommonReductionStatement` and `TameReductionStatement`. The
proof splits on the tameness of the root values. At a tame position the
residual group, its grading, both reductions and both nilpotence conditions
come from `TameReductionStatement`, and the split clause is passed on
unchanged. At any other position the residual group and the reductions come
from `CommonReductionStatement`, and the graded field holds vacuously. In
both cases the two `Compact` structures are given by `toCompact`, and they
are full.

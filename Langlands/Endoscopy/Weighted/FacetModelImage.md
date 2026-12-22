# The common residual group as an image of the full fixers

This module reduces `CommonReductionStatement` (`FacetModelPieces`) to two
statements about the action of full fixers on leading terms, and proves the
reduction in `commonReduction_of_pieces`. The residual group is the image of
the first full fixer in the permutations of the common grades
`t.grade v d`, for all depths `d` at once. The two statements say that the
kernel of this image map is open, and that the second full fixer has the
same image.

## Strict lattices

`Chart.Coordinates.exists_lattice_of_mem_strict` shows that a vector of the
strict lattice `f.strict v d` lies in a lattice `f.lattice v (d + δ)` for
some `δ > 0`. The strict bounds are finitely many strict inequalities: one
for each element of a finite generating set of the character lattice
`D.X`, and one for each root of `R`. The helper `exists_pos_gap` takes the
smallest gap among them. The bound for an arbitrary character follows from
the bounds on the generators, by induction on the span, because the pieces
of the tame grading are additive subgroups.
`Chart.Coordinates.lattice_add_le_strict` is the converse inclusion
`f.lattice v (d + δ) ≤ f.strict v d` for `δ > 0`. With
`Chart.Coordinates.smul_mem_lattice`, these give
`Chart.Coordinates.smul_mem_strict`: every element of the full fixer
preserves every strict lattice.

## The action on the common grades

Let `hr` be the range equalities `(f.leading v d).range = t.grade v d`, the
conclusion of the descent range theorem of `FacetDescent`. An element `g` of
the full fixer acts additively on `f.lattice v d` by the rational adjoint
action (`Chart.Coordinates.latticeAct`). Because `g` preserves the strict
lattice, which is the kernel of `f.reduce`, this action descends to the
common grade. `Chart.Coordinates.gradeAct` applies `g` to a lift chosen by
`Function.surjInv`; by `gradeAct_reduce` the result does not depend on the
lift. `Chart.Coordinates.gradeAction` is the resulting distributive action
of the full fixer on each common grade, and `Chart.Coordinates.gradePerm`
collects these actions into one homomorphism from the full fixer to
`(d : ℚ) → Equiv.Perm (t.grade v d)`. It satisfies `gradePerm_reduce`
(the action on the reduction of `X` is the reduction of `g • X`) and
`gradePerm_add`.

`gradePerm_eq_one_iff` says that `g` lies in the kernel of `gradePerm`
exactly when `f.leading v d (g • X) = f.leading v d X` for every lattice
vector `X` at every depth. `gradePerm_ker_eq` writes the image of the kernel
in the rational points as the set of rational points `g` with
`C.Fixes v g` that act trivially on leading terms in this sense.

`finite_gradePerm_range` shows that the image of `gradePerm` is finite when
the full fixer is compact and this set is open. The rational points form a
topological group (`rationalPoint_isTopologicalGroup`). The kernel is then
an open subgroup of the compact full fixer, so it has finite index
(`Subgroup.quotient_finite_of_isOpen`), and the image is isomorphic to the
quotient by the kernel (`QuotientGroup.quotientKerEquivRange`).

## A residual group from permutations

`Residual.ofPerm H₀ hadd` is the `Residual t v` given by a finite subgroup
`H₀` of `(d : ℚ) → Equiv.Perm (t.grade v d)` all of whose elements are
additive (`hadd`). Its group is `Shrink H₀`, a copy of `H₀` in the universe
of the residue field, which exists because a finite type is small. The
action on a grade is evaluation (`Residual.permAction`), pulled back along
`Shrink.mulEquiv`.

`Chart.Coordinates.reductionOfRange` builds a `Chart.Coordinates.Reduction`
onto `Residual.ofPerm H₀ hadd` from an equality
`(f.gradePerm hr).range = H₀` and the openness of the set of
`gradePerm_ker_eq`. The reduction map is `gradePerm` with values in `H₀`
(`Chart.Coordinates.toPerm`), followed by `Shrink.mulEquiv.symm`. It is
onto because `H₀` is the image. Its kernel is the kernel of `gradePerm`,
which is open by hypothesis. It is equivariant on leading terms by
`gradePerm_reduce`.

`gradePerm_eq_of_leading` compares two charts realizing the same transport,
with range equalities for both coordinate systems. Elements `g` and `h` of
the two full fixers induce the same permutations of the common grades when
`f.leading v d X = b.leading v d Y` implies
`f.leading v d (g • X) = b.leading v d (h • Y)`. The reason is that both
reduction maps are onto the common grade, so every element of the grade is
the reduction of some `X` and of some `Y`.

## The two statements

Both statements take the hypotheses of `CommonModelStatement`.
`KernelOpenStatement` concerns one chart, and `CommonImageStatement` two
charts over possibly different local fields.

- `KernelOpenStatement`: the set of rational points `g` with `C.Fixes v g`
  such that `f.leading v d (g • X) = f.leading v d X` for all lattice
  vectors at all depths is open. In Moy–Prasad terms, the elements of depth
  `0+` at the position act trivially on every graded piece
  `g_{v,r} / g_{v,r+}`, and they form an open subgroup.
- `CommonImageStatement`: for every `g` in the first full fixer there is an
  `h` in the second full fixer such that whenever `f.leading v d X` equals
  `b.leading v d Y`, also `f.leading v d (g • X)` equals
  `b.leading v d (h • Y)`. In the source, the reductive quotients of the
  special fibres of the two group schemes are identified with one group over
  the residue field, compatibly with the identifications of the graded
  pieces (Waldspurger, *Endoscopie et changement de caractéristique*,
  §§2.3 and 2.6–2.7).

Both statements follow from `CommonModelStatement`, so neither is stronger
than the target. Let a `CommonModel` be given. Its reduction maps are
equivariant on leading terms, and their kernels are open subgroups of the
full fixers. An element in the kernel acts trivially on leading terms. So
the set in `KernelOpenStatement` is a subgroup of the full fixer that
contains an open subgroup, hence it is open. For `CommonImageStatement`,
choose `h` with the same image in the residual group as `g`. Equivariance
on both sides then gives the required equality of leading terms. Both
arguments use the range equalities, which are part of every `Compact`.

## Assembly

`commonReduction_of_pieces` takes `FixedGradeStatement` and
`LiftGradeStatement` for both field universes, `FixerTopologyStatement` for
the first universe, `KernelOpenStatement` for both universes, and
`CommonImageStatement` in both orders of the two universes. It proves
`CommonReductionStatement` as follows. The range equalities give `gradePerm`
for both coordinate systems. `CommonImageStatement` in each order, through
`gradePerm_eq_of_leading`, shows that the images of the two full fixers
coincide. The compactness from `FixerTopologyStatement` and the openness
from `KernelOpenStatement` make the first image finite. The residual group
is `Residual.ofPerm` of this image, and `reductionOfRange` gives the
reductions of both full fixers onto it.

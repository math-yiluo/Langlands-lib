# The p-adic group `O_{2m+2}` and its identity component

Module: `Langlands.Endoscopy.Classical.TitsEvenFullTopology`, namespace
`Langlands.Endoscopy.ClassicalTits.Even`.

## Setting

`F` is a p-adic field (`PadicField p`) with its canonical topology, `d ∈ Fˣ`, and
`fullPoints m d ≤ GL_{2m+2}(F)` is the isometry group `O_{2m+2}` of the form with Gram
matrix `gramUnit m d` (module `TitsEvenFull`). Its subgroup `special m d` is the preimage of
the matrix model `points m d` of quasi-split `SO_{2m+2}` (module
`EvenOrthogonalMatrixModel`). The standard parabolic of a flag `s` in `O_{2m+2}` is
`fullP s`, with Levi `fullM s` and radical `fullN s`, built from `stableFlag s`. When
`FullParabolicStatement` holds, these subgroups form the parabolic `fullParabolic hf F s`.

The module supplies the topology and the comparison with `SO_{2m+2}` that are needed to
compare normalized parabolic induction on `O_{2m+2}` with induction on `SO_{2m+2}`. This is
the passage from `O_{2n}` to `G° = SO_{2n}` in AGIKMS Remark D.2.2 (tex label `appa-o1`).

## Topology

- `points_le_fullPoints`: `points m d ≤ fullPoints m d`, since `points m d` is the
  intersection of the isometry group with the kernel of the determinant.
- `isClosed_fullPoints`: `O_{2m+2}(F)` is closed in `GL_{2m+2}(F)`. It is the preimage of
  the Gram matrix under the continuous map `g ↦ gᵀ J g`.
- Scope `Langlands.Endoscopy.ClassicalTits.Even.PadicFull`: on `fullPoints m d` and on
  `special m d`, the instances `LocallyCompactSpace`, `TotallyDisconnectedSpace`,
  `NonarchimedeanGroup`, the Borel `MeasurableSpace` and `BorelSpace`. Both carry the
  subspace topology. `fullPoints m d` is locally compact because it is closed in
  `GL_{2m+2}(F)`, and `special m d` because it is open, hence closed, in `fullPoints m d`.
  They follow the scope `EvenOrthogonal.MatrixModel.PadicPoints` for `points m d`.
- `det_sq_eq_one`: an isometry has determinant `1` or `-1` (its square is `1`, since
  `det(gᵀ J g) = det J ≠ 0`).
- `isOpen_special`: `SO_{2m+2}(F)` is open in `O_{2m+2}(F)`. On isometries,
  `special m d` is the preimage of the open set of matrices with determinant different from
  `-1`. This uses that `2 ≠ 0` in `F`.
- `mem_special_iff`, `notMem_special_iff`: an isometry lies in `special m d` exactly when its
  determinant is `1`, and outside exactly when its determinant is `-1`.

## Comparison with the matrix model of `SO_{2m+2}`

- `specialEquiv : special m d ≃ₜ* points m d`: the isomorphism of topological groups
  forgetting the ambient `O_{2m+2}`. It is the identity on matrices (`specialEquiv_apply`).
- `fullN_le_special`: for every flag `s`, `fullN s ≤ special m d`. Its elements are
  conjugates of block unipotent matrices, which have determinant `1`.
- `specialParabolic hf s`: the parabolic `Component.part` of `special m d` obtained by
  intersecting `fullParabolic hf F s` with `special m d`. It is defined for every flag, since
  the radical always lies in `special m d`.
- `mem_specialParabolic_P`, `mem_specialParabolic_M`, `mem_specialParabolic_N`: under
  `specialEquiv`, the parabolic, Levi and radical of `specialParabolic hf s` correspond
  exactly to those of the standard parabolic `standardParabolic F (stableFlag s)` of the
  matrix model `points m d`. All three hold by definition.

## The two kinds of flags

- `reflection`: an element `ε` of `O_{2m+2}` outside `SO_{2m+2}` with `ε² = 1` is a
  `Component.Reflection` for `special m d`: it maps the nontrivial coset into
  `special m d`, because determinants multiply.
- `exists_reflection`: from `EpsilonStatement`, there is such an `ε` lying in `fullM s` for
  every flag `s` with no wing or with a wing after the last cut `m`.
- `exists_eq_mul`: if the parabolic `fullParabolic hf F s` contains such a reflection, then
  every element of `O_{2m+2}` is `a * b` with `a` in the parabolic and `b` in `SO_{2m+2}`.
  This is the covering hypothesis of `Tempered.InducedDiagonalStatement` with
  `H = special m d`.
- `fullP_le_special`: from `FullComparisonStatement`, for a flag `s` with a wing
  (`s.wing ≠ none`) and `s.cuts.last ≠ m`, `fullP s ≤ special m d`. The rational model
  `EvenOrthogonal.full m d` gives the proof. There, by
  `EvenOrthogonal.parabolicComponentStatement`, such a flag is not `Stable`, so its
  parabolic equals `s.connectedP ≤ EvenOrthogonal.special m d`. The isomorphism of
  `FullComparisonStatement` carries this parabolic to `fullP s` and
  `EvenOrthogonal.special m d` to `special m d`. Such parabolics satisfy the hypothesis
  `P.P ≤ H` of `Tempered.ZeroExtensionCompatibilityStatement` and of
  `Component.zeroExtension`.

The module does not transport normalized induction, Weyl lifts or intertwining operators
along `specialEquiv`. Results stated for `standardParabolic F t` on `points m d` apply to
`specialParabolic hf s` only after such a transport.

## Provenance

Derived. The topology follows `EvenOrthogonal.MatrixModel.PadicPoints`
(module `EvenOrthogonalJacquetCell`). The comparison and the dichotomy of flags implement, in
the matrix coordinates of `TitsEvenFull`, the structure used in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups* (arXiv 2410.13504v3), Remark D.2.2,
for `G = O_{2n}` and `G° = SO_{2n}`. A standard parabolic of `O_{2n}` either lies in
`SO_{2n}` or meets both components.

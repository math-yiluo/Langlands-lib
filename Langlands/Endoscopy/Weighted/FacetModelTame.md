# Tame residual models: descent, nilpotent leading terms and assembly

This module splits `TameReductionStatement` of `FacetModelPieces` into an
arithmetic descent and a nilpotence criterion, and assembles
`CommonModelStatement` of `FacetModel` from the named statements of
`FacetModelPieces`, `FacetModelImage` and this file. It states the descent
and the nilpotence criterion and does not prove them; its theorems are
assembly steps.

## Compatibilities

`TameCompatibility` is a family of conditions `K.holds f U L`, one for each
chart `C` over a local field in a fixed universe, coordinates `f` of `C`, a
residual group `M` at a position `v` of a transport `t`, a reduction
`U : f.Reduction M` of the full fixer of `C` at `v` onto `M`, and a reductive
realization `L : M.Grading` of the common grades. Such a condition records
how the cyclically graded reductive group `L.G` over the residue field, its
graded Lie pieces and its fixed group arise from the chart. In Waldspurger,
*Endoscopie et changement de caractéristique*, §§2.2, 2.6–2.7 and 2.9, the
group is the split group over the residue field with the action `θ_v` of the
tame inertia, and its graded pieces are the spaces `g_{v,r}`. Fintzen, *On
the Moy–Prasad filtration*, Theorem 4.1.1, compares Moy–Prasad quotients with
the graded pieces of such a cyclic grading. A comparison of this kind relates
the Lie structure of `L.G` to that of the chart.
The axioms of `Residual.Grading` alone do not, since they constrain only the
graded pieces as groups with an action.

`TameCompatibility.nilpotent` is the condition `f.NilpotentLeading L`. It
ignores the reduction.

## Statements

Both statements have the hypotheses of `TameReductionStatement`: the bound
`WaldspurgerGood N (ringChar k)`, the rank bound, normalization by common
words, realization of the transport, a position `v`, and residue
characteristic prime to the denominators of all values `v (root a)`.

- `TameDescentStatement K K'`: for two charts `C` over `F` and `E` over `F'`
  (universes `u` and `u'`) and coordinates `f`, `b`, there are one residual
  group `M`, one grading `L : M.Grading`, and reductions `U : f.Reduction M`
  and `V : b.Reduction M` with `K.holds f U L` and `K'.holds b V L`. The
  grading satisfies `Grading.Split` whenever the first chart torus contains a
  maximal split torus over `F`; this clause is the split clause of
  `TameReductionStatement` word for word.
- `TameNilpotentStatement K`: for one chart and any `f`, `U` and `L` with
  `K.holds f U L`, the leading terms in the common grade of rational lattice
  points on the geometric orbit of a toral vector of strictly greater depth
  are nilpotent in `L`, that is `f.NilpotentLeading L`. This is the
  toral-orbit form of Lemma 3.3 of Waldspurger, *Endoscopie et changement
  de caractéristique*.

## Theorems

- `tameNilpotent_nilpotent`: `TameNilpotentStatement` holds for
  `TameCompatibility.nilpotent`, by definition.
- `tameReduction_of_pieces K K'`: `TameDescentStatement K K'`,
  `TameNilpotentStatement K` and `TameNilpotentStatement K'` imply
  `TameReductionStatement`. The proof takes `M`, `L`, `U`, `V` and the split
  clause from the descent and applies the nilpotence criterion once on each
  chart, in its own field universe.
- `tameDescent_of_tameReduction`: `TameReductionStatement` implies
  `TameDescentStatement` for the nilpotence compatibility in both universes.
  Together with the previous theorems, `TameReductionStatement` holds exactly
  when some pair of compatibilities satisfies the descent and both
  nilpotence criteria. The decomposition asks for nothing stronger than the
  tame reduction.
- `commonModel_of_named K K'`: `CommonModelStatement` in the universes
  `u` and `u'` follows from `LiftGradeStatement` and `FixerTopologyStatement`
  in both universes, `KernelOpenStatement` in both universes,
  `CommonImageStatement` in both orders of the universes,
  `TameDescentStatement K K'`, `TameNilpotentStatement K` and
  `TameNilpotentStatement K'`. The descent range uses the theorem
  `fixedGrade` of `FacetFixedGradeProof` in both universes. The proof is
  `commonModel_of_pieces` applied to `commonReduction_of_pieces` of
  `FacetModelImage` and to `tameReduction_of_pieces`. Its axioms are
  `propext`, `Classical.choice` and `Quot.sound`.

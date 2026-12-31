# The compact induction theorem over general coefficients

Compact induction over arbitrary coefficient fields of characteristic different from the residue characteristic. The group and coefficient fields can live
in different universes. All covers and coefficients share the same
reduced building, depth families, and depth-zero reductions.

The existential witnesses are a Kaletha–Prasad datum satisfying its group axioms and a compatible chart. The filtration comparison and a reductive reduction at every point precede the universal quantifier on the coefficient field. The two conjuncts for each field give the ordinary and genuine assertions and specify a common choice of orbits.

`assemble` uses existence of the building data, rational descent, a common special compact basis, local splittings and character filtrations. [The main theorem](../CuspidalInduction.lean) supplies each of these inputs.

## Declarations

- [`CompactInductionStatement`](CompactInductionStatement.lean#L20)
- [`CharacterGroups`](CompactInductionStatement.lean#L37) — The common input from the two character-filtration theorems. This only speaks about the building and its groups.
- [`assemble`](CompactInductionStatement.lean#L47)

## Direct inputs in this proof

[Simultaneous](Simultaneous.md)

## Used in

[Character Filtration](CharacterFiltration.md)

[Lean source](CompactInductionStatement.lean) · [Compact induction theorem](../CuspidalInduction.md)

# Grouping the support of the plain stable expansion

This module implements the finite grouping used in the central period argument of James Arthur, *A stable trace formula II. Global descent formulas*, §2, pp. 26–28. It gives a sufficient condition for a separated projected expansion from matching data for the translated entries. It uses the plain stable descent formula, including vanishing at noncentral unstable labels, and assumes simply connected derived group upstairs.

## One projected label

`PlainStableRows.Block` takes a finite set of plain indices at each translate. It records the quotient arithmetic comparison, a finite bound on the outer classes assigned across all translates, and a partial assignment to classes in this bound with nonzero indicator. Every nonzero indicator branch has a section and a `MatchedRow` for exactly the labels assigned to that branch. This compares the individual geometric classes and unipotent coordinates using plain descendant data, with injectivity and coverage of the nonzero entries. The section and matching may vary with the translate.

`row` applies the resulting finite row identity. For a class outside the bound the assigned set is empty. Its row vanishes by the same calculation when the indicator is nonzero, and by definition when it is zero. This gives finite support of the row family. If every index in the given sets is assigned, `total` sums the rows by the finite fibrewise sum formula. The unassigned fibre is empty, and the uniform bound allows passage to the finite-support sum over all classes.

## All projected labels at a separating test

`plainSupport` takes the exact support on the full extended basis from the geometric expansion. A main block there yields a `Partition` including its row identities. `Grouping` gives a finite list of other projected labels, a second assignment and a complete block for each other label on the part left to it. All use the same central period up to the specified equalities. The nonzero masses computed with plain unipotent coefficients must lie in a given set of indices.

It suffices to assign every contributing admissible plain lift. Indeed a nonzero residual term at a `PlainStableRows.Test` has such a lift by `from_support`. The test kills unstable central evaluations, so this step requires no central vanishing theorem. `projectedRows` uses this fact for the unused terms, `Block.finite` for the support of each other row family and `Block.total` for its grouped identity.

`separatedOfGrouping` assumes these lift and matching data on the intersection of the prescribed test set with the simultaneous separating tests, using the same discrete set to control the other masses. It constructs `SeparatedExpansion` on that domain. The existence of such lifts, the matchings, the uniform finite bounds for each lift and the discrete mass bound across tests remain explicit inputs.

# Paired auxiliary tables on a diagonal model

Use the diagonal model for trivial induction from the first Levi and a section satisfying the transversality condition. A `BranchList` enumerates the exceptional places downstairs without repetition and specifies a branch above each one. `BranchTables` assigns a mass-one table to the split branch and to each of these exceptional branches. The table must satisfy `AtEvaluation` for the invariant values of the section in that branch, with its own residue degree. All tables use a single real frame for the first datum.

## Existence

Assume lattice compatibility in the given prime characteristic, the Weyl group order condition on the first side, and invariant Levi directions. The split branch has discriminant order zero by `splitAuxiliary_order`. On each exceptional branch `BranchList.order` bounds the order by one. Thus each branch supplies a simple evaluation. `BranchTables.nonempty` applies `Table.exists_atEvaluation` at the split place and chooses the resulting tables pointwise on the exceptional support. No compatibility of lifts at different branches is used here.

## Removal

The list `tables` starts with the split table and continues in the specified order downstairs. Its length is one plus the number of exceptional places, including when that number is zero. For an invariant frame, every member of the list is removable by the single-evaluation calculation. `Whole` asks for matching of the retained table convolved with this ordered product. `Whole.compared` uses precisely this list and the removal result to deduce `Table.Compared`. The matching of the whole product remains a hypothesis.

# Initial comparisons on a chosen packet row

`InitialBranchStatement` gives `T.Previous` and a witness of `InitialBranchComparison` for the same Jacquet table, permutation and inducing parameter. The latter is the input of `StarInitialBranchStatement`. This is a conditional reduction for the use of AGIKMS, Lemma 7.2.2, in §7.3.

`InitialBranch.Inputs` collects data that make sense before singling out the ambient summand.

* The standard module assumptions are those of `InitialMVW.Inputs`, compatibility of the block labels with double duality, and good tempered residual support for the standard data of duals of good tempered members.
* The permutation $U$ goes from co-tempered to tempered labels. Its inverse fixes the discrete occurrences specified by `InitialDiscrete`. The Jacquet runs use this same permutation and the indicated negative operators at lengths at least two.
* The table is admissible. At absent blocks of length at least two, the transferred stable sum vanishes on reduced occurrences. The hypotheses on families give separation and bounded one-pair comparisons. `InitialBranch.Line` requires unitary induction on families with a length-one block or an active column. The isolated packet comparison only concerns nonzero columns over discrete occurrences missing the whole class.
* `InitialPacking.Models` supplies induction in stages, permutations and the maps used for packing on the specified nonzero Jacquet coefficients.

The row supplies actual negative operators, compatible parabolics, the two presentations in `InitialMoves.Inputs`, and exclusion of bad parity for tempered descriptions of a good member. The extra unitary line is requested for a good distinguished block of odd length when its length-one block is absent. The two commutation conditions and the isolated rank-one identity are restricted to the classes required by the branch.

The implication uses `InitialMVWStatement`, `InitialMovesStatement`, `InitialPackingStatement`, `JacquetProjectionStatement` and `InitialBoundedStatement`. The isolated rank-one rule and the representation-theoretic inputs above remain hypotheses. The conclusion gives the comparisons used before imposing almost supercuspidality.

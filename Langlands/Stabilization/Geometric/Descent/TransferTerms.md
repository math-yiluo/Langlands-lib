# Transfer in the proper and supplementary terms

Arthur, *A stable trace formula II. Global descent formulas*, §6,
pp. 73–76, combines (6.2) and (6.3) and uses Lemma 4.2 on the
support of the stable unipotent coefficients. Here each calculation
assumes `ExtendedTransferStatement`, an admissible ordinary label and
`ColumnData` at the specified lift. These data include the regular
comparison and the derived coefficient system. The calculations do
not establish their existence or the identification of global parameters.

For a proper row, fix its `Model` and a lift `d` with nonzero indicator,
and assume matching for the proper auxiliary transfers. For a stable
unipotent label $b$ with nonzero descendant coefficient, `factor_eq_lower`
rewrites the transfer factor by `entry_jordan`. Its stable argument is
exactly the Jordan transport of $b$ by `stableIndex_eval`, so
`ColumnData.entry` gives $\Theta\Delta_b$ with the lower transfer
entry $\Delta_b$ at the ordinary coordinate of the column.
`ProperRow.Model.lowerTerm` uses this product with the same reciprocal
outer automorphism order, Tamagawa quotient, reciprocal component
order and stable coefficient as `classTerm`, for the same choice of
ambient Tamagawa data. `classTerm_eq_lower` holds at every $b$ since
both products vanish if the coefficient vanishes.

For the principal transfer, fix a lifted stable index over the semisimple
part of the ordinary label. Assume the comparisons, ellipticity and lift
conditions of `LiftedIndex.Common` and simply connected derived group.
`Common.supplement_eq_lower` applies `Common.supplement_eq` and compares
the resulting summands. The range of `stableIndex` gives a stable
ambient label, and `stableIndex_eval` identifies its distribution.
For nonzero coefficients this permits the same substitution using the
principal transfer. At zero coefficients both summands vanish again.
The supplementary sum is therefore the finite-support sum of
`LiftedIndex.lowerTerm`, with the Tamagawa quotient `ratio` unchanged.

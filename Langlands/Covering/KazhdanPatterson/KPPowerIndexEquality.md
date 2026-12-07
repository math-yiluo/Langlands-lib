# Equalities of the power indices

Let \(B\) be a nonempty block shape, \(S\) a refinement, and \(C = B.\mathrm{flatten}\,S\).
Inside the product \(\widehat G\) of the block covers, write \(M\) for the product of the
covered refined Levis, \(\widehat N\) for the determinant-power tuples and \(\widehat Z\)
for the tuples of central elements. Write \(Q=M\cap\widehat N\).

`index_sup_blockCoverPowerSubgroup_eq` identifies the index of \((\widehat Z\cap M)Q\) in
\(M\) with the index of \(\widehat Z\widehat N\) in \(\widehat G\). The map from \(M\) to
the quotient of \(\widehat G\) by \(\widehat Z\widehat N\) is surjective, since the refined
Levi of each block realizes every determinant. The centre of each block cover lies in its
refined Levi, so the kernel consists exactly of the products of central tuples with elements
of \(Q\).

Write \(L_C\) and \(L_B\) for the covered fine and coarse Levis, \(Z_C\) and \(Z_B\) for
their ambient centres, and \(N_B\) for the coarse determinant-power subgroup.
`index_sup_range_fineLeviPowerMap_eq` identifies the index of \(Z_C\varphi(Q)\) in \(L_C\),
where \(\varphi=\texttt{fineLeviPowerMap}\), with the index of \(Z_B N_B\) in \(L_B\).
The map from \(L_C\) onto \(L_B/(Z_B N_B)\) is surjective because one can match each
coarse block determinant by a matrix in its refined Levi. The kernel consists of a central
element times the lift of a power tuple, using `mem_sup_range_fineLeviPowerMap` in one
direction and the determinant-power condition for `blockCoverLift` in the other.

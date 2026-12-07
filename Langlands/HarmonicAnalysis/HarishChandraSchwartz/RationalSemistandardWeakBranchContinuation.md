# Forward dual continuation on a weak Jacquet branch

Fix a component `t`, an index `q`, a lift `n` of a semistandard Weyl class and
a representative `A`. Let `g` be the compact point of `n`, `χ_g` the conjugate
of the presenting cocharacter of `t` by `g`, and `B_g` the conjugate inducing
representation on the Levi of `χ_g`. The opposite parabolic `P̄'` and the target
parabolic `P'` of the semistandard Weyl comparison are the rational parabolics
of the cocharacter `ξ` of the opposite presentation of `q` and of its inverse
`ξ⁻¹`. The weak Jacquet branch `weakJacquetBranch C n A` (module
`RationalSemistandardWeakJacquetBranchData`) is `B_g` read on the dynamic Levi
of `ξ`, which has the same centralizer as `χ_g`.

The private equalities `branchParabolic_eq`, `branchRadical_eq`,
`branchOppositeParabolic_eq` and `branchOppositeRadical_eq` identify the
parabolics and radicals of `P̄'` and `P'` with those of `ξ` and `ξ⁻¹`.
`weakJacquetBranchDualEquiv` compares the smooth dual of `B_g`, pulled back along
the change of Levi, with the smooth dual of the branch; the underlying linear
functionals are unchanged, so it preserves evaluation of each dual vector
(`weakJacquetBranchDualEquiv_preservesEvaluation`). `weakBranchIwasawa` and
`weakBranchOppositeIwasawa` give the compact factorizations `G(F) = P K` for the
parabolics of `ξ` and `ξ⁻¹`.

`weakBranchForward` transports a rational continuation of the dual compact
standard operator from `P̄'` to `P'` on the contragredient of `B_g` to a forward
continuation on the contragredient of the branch, by
`compactContinuationEqualPairReindex` (module
`DynamicCommonLeviContinuationReindex`). Along the parameter change of that
module, `weakBranchForward_fullDomain` matches the full convergence domains,
`weakBranchForward_regular` the regular regions and `weakBranchForward_apply`
the continued operators on compact sections. `weakBranchOriginal_existsOpen` and
`weakBranchForward_existsOpen` give nonempty open subsets of the convergence
domains. `weakBranchOriginal_operatorAt` identifies the operator selected by
`compactOperatorAt` with the continued operator at any regular parameter. For a
representative regular in the sense of `RegularRepresentative`,
`weakBranchOriginal_existsRegular` gives a continuation regular at the trivial
parameter, and `weakBranchForward_regular_one` transfers this regularity to the
inverse trivial parameter of the branch.

This comparison aligns the standard operators in Waldspurger, *La formule de
Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*, J. Inst. Math.
Jussieu 2 (2003), V.1.1 (printed pp. 289–292) and V.3.1 (printed p. 295).

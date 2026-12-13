# Real compact Casimir decomposition of finite distributions

For a Casimir form `B` and a regular two-sided Haar measure `μ`,
`compactDistributionAction` is right multiplication by the compact Casimir
operator on smooth tests. The invariant right orbit span from
`CompactDistributionDerivative` ensures this map takes values in the
K-finite distribution algebra. Its real eigenspaces
`compactDistributionEigenspace` form an internal direct sum, with sum map
`compactDistributionSumEquiv`. The lemma `compactDistributionSumEquiv_lof`
identifies this map on each summand with the inclusion.

This is an algebraic consequence of orbit finiteness and the symmetry of the
compact Casimir on tests. Write $L a=aC$ for the action and $j$ for the
inclusion of smooth tests into $L^2$. For a test $p$ let $d_p a$ denote the
dual test satisfying
$$
\langle j(d_p a), jf\rangle = \langle jp,j(af)\rangle .
$$
The maps $j d_p$ separate distributions by `operatorTestPairing_injective`.
If $La=z a$ and $u=d_p a$ has nonzero image in $L^2$, then
$\langle ju,j(Cu)\rangle=z\langle ju,ju\rangle$. Symmetry gives $z\in\mathbb R$.
Suppose now that $b=La-za$ is a nonzero eigenvector for $z$. With $u=d_p b$
and $ju\ne 0$, `compactCasimirTestAction_distributionDualTest` gives $Cu=zu$.
Pairing the expression for $b$ with $u$ then gives $\langle ju,ju\rangle=0$,
a contradiction. Induction on the power of $L-z$ therefore reduces generalized
eigenvectors to eigenvectors. On the finite right orbit span of each element,
Mathlib's `Module.End.iSup_maxGenEigenspace_eq_top` supplies the spanning
property. Independence follows from distinct eigenvalues.

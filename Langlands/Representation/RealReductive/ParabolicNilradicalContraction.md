# The nilradical and contraction

For a parabolic pair, let \(H_0\in\mathfrak a\) be its distinguished regular
element and \(q=\exp H_0\) in the unit realization. The theorem
`ParabolicPair.nilradical_eq_lieAlgebra_inf_contractionSpace` identifies
\(\mathfrak n\) with the vectors of \(\mathfrak g\) that converge to zero under
conjugation by \(q^{-m}\). The theorem `ParabolicPair.toUnits_mem_contractUnits_iff`
identifies the subgroup \(N\) with the preimage of the contracting subgroup
in the unit realization.

Each positive root space is contracted by the inverse powers of \(q\).
For the reverse inclusion, `RealReductiveGroup.contractionSpace_comap_lieAlgebra`
identifies the contracting vectors in \(\mathfrak g\) with the sum of the
positive eigenspaces of \(\operatorname{ad}H_0\). On each such eigenspace,
the restrictions of \(\operatorname{ad}H\) for \(H\in\mathfrak a\) commute and
are symmetric for the positive involution trace form. Symmetry follows by
applying the adjoint identities for left and right multiplication to their
difference. The joint eigenspaces of the restricted operators span the
eigenspace of \(\operatorname{ad}H_0\).

For a nonzero joint eigenvector \(X\), choose a linear functional \(\ell\)
on \(\mathfrak g\) with \(\ell(X)=1\). The eigenvalues of \(X\) are the values
of the linear form \(H\mapsto\ell([H,X])\). This form is a restricted root
because \(X\) is nonzero and its value at \(H_0\) is the positive eigenvalue.
Thus each joint eigenvector belongs to \(\mathfrak n\).

The exponential bijection for contracting subgroups then writes each
contracting unit as the exponential of a vector in \(\mathfrak n\).
Injectivity of the realization identifies its group preimage with the
corresponding generator of \(N\). The exponential generators of \(N\)
already lie in the contracting subgroup by `ParabolicContraction`.

The contraction uses the regular element of the positive root system in
Wallach, *Real Reductive Groups I* (1988), §§2.2.6–2.2.7, printed pp. 50–51.
The proof connects the root-space and contracting-subgroup constructions
through simultaneous diagonalization.

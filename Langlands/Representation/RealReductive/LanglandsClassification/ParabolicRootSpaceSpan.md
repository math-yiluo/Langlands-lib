# Spanning by parabolic root spaces

The theorem `parabolicRootSpaceSpan` expresses the Lie algebra as the
sum of the root spaces of any parabolic split part, including the zero
root space.

The proof equips the Lie algebra with the positive inner product
\((X,Y)\mapsto B(X^\dagger,Y)\). For \(H\) in the split part,
\(H^\dagger=H\) makes \(\operatorname{ad}H\) symmetric for this form.
The commuting split elements give commuting adjoint operators, so their
joint eigenspaces span the Lie algebra. For a nonzero common eigenvector
\(X\), choose a linear form \(\ell\) with \(\ell(X)=1\). Its eigenvalue as a
function of \(H\) is \(\ell([H,X])\), a linear form on the split part.
Thus each common eigenvector belongs to a root space as defined by
`ParabolicPair.rootSpace`.

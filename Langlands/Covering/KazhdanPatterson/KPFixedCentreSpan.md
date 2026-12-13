# Restricting a spectral span to the prescribed central character

`kpCentralEigenspace` is the subspace of the automorphic \(L^2\) on which
right translation by every element of the covered centre acts by a specified
character \(\Omega\). It implements the full central character convention of
Flicker–Kazhdan, *Metaplectic correspondence* (1986), pp. 53–54 and §18.
The following Hilbert space argument concerns the spanning condition used in
[`KPFixedCentreTraceExtraction`](KPFixedCentreTraceExtraction.md).

Write \(M\) for this eigenspace. It is an intersection of closed equalizers,
and centrality makes it invariant under all translations. Its orthogonal
complement is invariant as well, since translation is an isometry and inverse
translation preserves \(M\).

`IsKPDiscreteAutomorphicRepresentation.central_dichotomy` says that a discrete
subspace \(V\) lies in \(M\) or in \(M^\perp\). Indeed, \(V\cap M^\perp\) is
closed and invariant, hence all of \(V\) or zero. In the zero case take
\(x\in V\) and let \(P\) be orthogonal projection onto \(M\). For a central
\(z\), the vector \(R(z)x-\Omega(z)x\) is unchanged when \(x\) is replaced by
\(x-Px\). Thus it lies in both \(V\) and \(M^\perp\) and vanishes. This proof
does not require choosing central characters on the discrete subspaces.

`HasKPCentralAction.le_closedSpan_sector` starts with any family of genuine
discrete subspaces \(X_i\) whose closed span contains \(Y\subseteq M\).
Projection fixes each summand with central action \(\Omega\) and kills every
other summand by the dichotomy. The inverse image under \(P\) of the closed
span of the retained subspaces is closed and contains every \(X_i\), hence
also \(Y\). Since \(P\) fixes \(Y\), the retained family suffices. The input
family need not be pairwise orthogonal. Its original spanning property and
any trace identity on it are separate issues.

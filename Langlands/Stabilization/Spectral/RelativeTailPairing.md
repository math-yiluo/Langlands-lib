# Relative truncation in a one-sided tail pairing

`RelativeTailPairingStatement` gives an expansion over **all** proper
standard parabolics. It is derived from Arthur's cancellation identity
`truncationCancellation`, the mixed estimate `MixedLeviCutoffStatement`
and unfolding on the norm-one quotient. The expansion is useful in
counting discrete eigenrows for the convergence of spectral sums.

Fix the induction data, a maximal split torus, a generic cocharacter and
relative root reflection data. Assume the maximal compact is Iwasawa for
every standard parabolic and satisfies positive torus compatibility for
every indicated Siegel setup. At the minimal parabolic assume bijectivity
of restriction to the torus. Write $\Delta$ for the simple relative roots.

There exists $c\in\mathbb R$ such that the following holds whenever
$\alpha(T)>c$ for all $\alpha\in\Delta$. Let $f,g$ represent the canonical
$L^2$ eigenrows $x,y$ in the sense of `RepresentsEigenrow`. Their frames,
finite levels and eigenvalues may differ. For every $S\subsetneq\Delta$,
the function
$$
 z\longmapsto (\Lambda^{T,S}g)(z)\,\tau_S^G(H_0(z)-T)\,\overline{f(z)}
$$
is integrable on $P_S(F)\backslash G(\mathbb A_F)^1$ with the quotient
measure from Haar measure on $G(\mathbb A_F)^1$ and counting on $P_S(F)$.
For any complete subspace $E$ whose orthogonal projection $P_E$ realizes
canonical truncation at $T$, one has
$$
 \langle x,y-P_Ey\rangle =
 \sum_{S\subsetneq\Delta} \int_{P_S(F)\backslash G(\mathbb A_F)^1}
 (\Lambda^{T,S}g)(z)\,\tau_S^G(H_0(z)-T)\,\overline{f(z)}\,dz .
$$
The inner product is linear in the second entry. The threshold is
independent of both rows and of $S$.

Here $\tau$ cuts out the positive chamber by the simple roots on the
projected height. The alternating signs and dual chamber conditions occur
inside the relative truncation $\Lambda^{T,S}$. In particular, the formula
retains the constant terms at indices strictly below $S$. No vanishing
condition on those terms or disjointness of the parabolic supports is used.

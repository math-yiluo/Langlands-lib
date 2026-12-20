# Changing a Weyl representative by a central Levi element

This is a comparison for the choice of representatives discussed in AGIKMS, arXiv:2410.13504v3, §2.6 pp. 51–52. The group-theoretic input is a `CentralShift` of the source parabolic $D$, specified by $z\in Z(M_D)$. It applies when the other representative is $wz^{-1}$. No assertion about the choice of $z$ for any particular root datum is required for this lemma.

`conjugator` uses $z$ to transport the source decomposition to itself. Centrality shows that the transported inducing action has the very same matrices. Thus `identify` uses the identity linear equivalence. `segment` pulls the original source and target functionals back using this identification and `Conjugator.residualTarget`, respectively. On the target the product $(wz^{-1})z=w$ has trivial discrepancy, so this identification too is the identity on values.

Suppose the normalized inducing action at $z^{-1}$ is scalar $\alpha\ne0$. `ActsBy` includes the half-modulus in this hypothesis. By parabolic covariance `map_left` identifies left translation by $z$ with multiplication by $\alpha$ after applying `identify` on the sections.

Assume the two unnormalized operators are given by their weak integrals and the quotient measures correspond via the identity on representatives. With closed source Levi and smooth inducing data, `Conjugator.coefficient` applies. If $C'$ works for the shifted segment then for every section $f$ of the original induction one has

$$
 C'\Omega'(J f)=\alpha\,\Omega(f).
$$

Consequently `CentralShift.coefficient` gives the coefficient $C$ on the original segment when $C'=\alpha C$. Only the nonzero central scalar is cancelled. The formula also works when the scalar coefficients vanish.

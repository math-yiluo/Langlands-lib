# The kernel parameter of the comparison cocycle

`ComparisonParameterStatement` computes the restriction of the dual comparison cocycle to the kernel torus of a z-extension. It is the inverse of the auxiliary character parameter times the projected difference of the auxiliary section from the splitting. If this difference projects to a coboundary, the restriction corresponds to the inverse auxiliary character and the inverse comparison restricts to the auxiliary character, in either normalization.

Fix a matrix endoscopic datum, a z-extension $Z_1\to H_1\to H$ with a compatible dual realization, and an embedding $f$ of the endoscopic extension in the auxiliary L-group. Assume $\widehat H_1$ is closed in the matrix model. Use a [realizable intermediary](Intermediary.md), dual sections $S,V$ for the auxiliary and original groups, and lift ratios $r,s$ on the intermediary with projection $p$. Write $b$ for the [comparison](AuxiliaryComparison.md) specified on a lift $x$ by
$$
 b(p(x))=[r(x)^{-1},s(x)].
$$
In the notation of §4.4 these coordinates are $t_1$ and $t^{-1}$. Let $\rho$ satisfy the [restriction formula](DualRestriction.md) on the quotient. Write $\pi$ for the projection of $\widehat H_1$ onto $\widehat Z_1$.

For the splitting $d.s$ and the section $S.g$, `DualSection.component` is $c(w)=S.g(w)d.s(w)^{-1}$ and `DualSection.sectionParameter` is $u=\pi\circ c$. With $b_f$ the [projected parameter](ZParameter.md) of $f$, the formula and the precise criterion for equality of representatives are
$$
 \rho\circ b=u b_f^{-1},\qquad
 \rho\circ b=b_f^{-1}\ \Longleftrightarrow\ \forall w,\ c(w)\in d.i(\widehat H).
$$
For the character assertions the action on the dual centre must agree with the given Galois action and a torus correspondence is supplied. If $u$ is a coboundary, $\rho\circ b$ corresponds to $\lambda_{H,n}^{-1}$ and $\rho\circ b^{-1}$ corresponds to $\lambda_{H,n}$, with $\lambda_{H,n}$ as in [Lambda](Lambda.md). The statement leaves the coboundary condition on the section explicit. It concerns restriction of the torus parameter alone.

The correspondence hypothesis is [the torus version](../TransferFactor/ToralRelativeStatements.md), which requires `IsTorus` for each group scheme in the pairing, naturality and orbit laws.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.2 pp. 21–23 for the dual projection and auxiliary character, §4.4 p. 45 for the representatives of the comparison cocycle. The formula with the section term is obtained by applying the projection to the first coordinate.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14 for the auxiliary character in both conventions. The inverse character follows by multiplicativity of the torus correspondence.

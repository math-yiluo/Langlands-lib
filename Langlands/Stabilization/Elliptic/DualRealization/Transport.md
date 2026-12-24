# Transport along a matrix conjugation of L-groups

Let $\mathcal G,\mathcal G'\subset\mathrm{GL}_n(\mathbb C)\times W$ be subgroups, and let $x\in\mathrm{GL}_n(\mathbb C)$ satisfy $(x,1)\,\mathcal G\,(x,1)^{-1}=\mathcal G'$ (in Lean `ConjAct.toConjAct (MonoidHom.inl _ W x) • 𝒢 = 𝒢'`). The module records what this conjugation transports.

## Main results

- `mem_conj_iff`: $(g,\sigma)\in\mathcal G\iff(xgx^{-1},\sigma)\in\mathcal G'$.
- `dual_conj_iff`: the case $\sigma=1$. Conjugation by $x$ carries the dual group `MatrixLGroup.dual` of $\langle n,\mathcal G,c\rangle$ onto that of $\langle n,\mathcal G',c'\rangle$.
- `conj_entries_polynomial`: if the entries of $r\mapsto u(r)$ are polynomial in $r$, so are the entries of $r\mapsto A\,u(r)\,A^{-1}$.
- `isDualRoot_of_conj`, `isDualRoot_conj_iff`: let $A$ carry the first dual group into (resp. onto) the second. Let $j$, $j'$ be embeddings of the complex dual tori of choices $a$, $b$, and let $\ell:X_*(a)\simeq X_*(b)$ satisfy $A\,j(z'\circ\ell)\,A^{-1}=j'(z')$. Then $x$ is a dual root of $j$ in the sense of `IsDualRoot` (module `Langlands.Stabilization.Elliptic.DualModel`) if (resp. if and only if) $\ell(x)$ is a dual root of $j'$. The additive one-parameter subgroup $u$ of the first is replaced by $r\mapsto A\,u(r)\,A^{-1}$. For the converse, the conjugation by $A^{-1}$ along $\ell^{-1}$ is used (`conj_symm`).

These are direct computations from the definitions.

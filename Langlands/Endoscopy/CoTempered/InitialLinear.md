# Proper Jacquet vanishing on the general linear factor

`InitialLinearStatement` gives the general linear vanishing required in `InitialImageStatement`. This is a derived input toward the duality step of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124.

Let $F$ be a nonarchimedean local field in universe $g$. For a rational chart $C$ over $F$ and a topological group isomorphism $a:C(F)\simeq\mathrm{GL}_n(E)$, `BlockRadicals` means that for every proper subset $I$ of the simple roots there is a block shape $B$ with $P_B\ne\mathrm{GL}_n(E)$ for which $a(U_I)=U_B$. The field $E$ has a given topology.

* For $E=F$ and every $n$, the chart `chart F n` uses the diagonal torus and weights $-j$ in order, starting at zero. Its identification `matrices F n` with the matrix group satisfies `BlockRadicals`.
* For any $C,a$ satisfying `BlockRadicals` and any smooth complex $Y$ on $\mathrm{GL}_n(E)$ with carrier in universe $\max(g+1,r)$ satisfying `GeneralLinear.IsSupercuspidal`, the normalized Jacquet module of $a^*Y$ at every proper standard index of $C$ is a zero object. This assertion uses no irreducibility hypothesis.

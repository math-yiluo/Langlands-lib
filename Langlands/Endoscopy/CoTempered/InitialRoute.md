# Connected coordinates and the two multiplicity comparisons

`InitialRouteStatement` combines the rational product calculation and the connected multiplicity comparison for use in the Aubert argument of AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. The result is derived for a single table Levi $P$ with coordinates $\mathrm{GL}_m(E)\times H'$ inside $H$. The group indices refer to a packet table with point universe $g$ and complex carrier universe $\max(g+1,r)$. Fix a table duality $\delta$ and a continuous group automorphism $\varphi$ of the matrix group with continuous inverse.

`InitialRoute.Connected` requires rational charts $D,C,R$ over one nonarchimedean local field, identifying the points with $H,\mathrm{GL}_m(E),H'$ respectively. The distinguished subgroups of $H,H'$ must be the whole groups and $\delta$ must agree on their labels with the transported connected Aubert duals. The other requirements are as follows.

* The relative Weyl group of $D$ has a finite enumeration. For some standard index $J$ and lift $n$ of `longestRep` at $J$, both $J$ and its associated index $J'$ match the same $P$ on the parabolic, Levi and radical.
* The chart on $M_{J'}$ splits into $C,R$ with the table coordinates and the product matching of parabolic families in `InitialImageStatement`. The matrix chart satisfies `InitialLinear.BlockRadicals`.
* In these table coordinates $x\mapsto n^{-1}xn$ from $M_J$ to $M_{J'}$ acts by $\varphi$ on the matrix factor and by a fixed inner automorphism on $H'$.

For any irreducible supercuspidal $Y$ on $\mathrm{GL}_m(E)$ this implies `InitialRoute.Compared`. For every pair of labels $\pi,\tau$ on $H,H'$ and every natural number $j$, both equivalences below hold, including for $j=0$.

1. The multiplicity of $\pi$ in normalized induction of $Y\boxtimes\tau$ is $j$ if and only if that of $\delta\pi$ in induction of $Y\boxtimes\delta\tau$ is $j$.
2. The multiplicity of $Y\boxtimes\tau$ in normalized Jacquet restriction of $\pi$ is $j$ if and only if that of $\varphi^*Y\boxtimes\delta\tau$ in restriction of $\delta\pi$ is $j$.

The counts use actual Jordan–Hölder multiplicity predicates and the same table parabolic throughout. The existence of the stated coordinates remains a hypothesis.

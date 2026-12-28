# Comparing conjugacy on a small exponential chart

`ExpChartStatement` is an auxiliary statement for the reduction to a group kernel in Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3–5, pp. 63–64. It isolates two properties needed to extend functions by zero across a chart boundary and to change variables in the kernel.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ an affine group scheme locally of finite type over $F$. Take a unitary additive character, a [kernel](../LieKernel/Comparison.md) $P$ and a [normalization](../LieKernel/Analysis.md) $N$ for it. Write $dX=P.dx$, $dg=P.dg$ and $a=N.a$ for the ambient exponential measure factor.

There exists an open partial homeomorphism $e$ from the rational Lie algebra to $G(F)$ satisfying `IsTraceChart N e`. It takes $0$ to $1$ and realizes the Lie exponential everywhere on its source. For any $X,Y$ in that source and any $g\in G(F)$,
$$
e(Y)=g e(X)g^{-1} \quad\Longleftrightarrow\quad Y=\operatorname{Ad}(g)X.
$$
There is a neighborhood $U$ of $0$ in the source such that every open $V\subseteq U$ satisfies $dg(e(V))=a\,dX(V)$. In particular $V$ need not contain $0$. No invariance of the source or of $U$ under conjugation is asserted.

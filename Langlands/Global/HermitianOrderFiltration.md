# Scalar filtrations of a projected frame lattice

`IsFrameOrderLevel σ a c N I` packages a sufficient condition for the
congruence and filtration hypotheses in `HermitianFrameAxisHaar`.
Here the scalar $c$ satisfies $c+c=1$, the unit $a$ is symmetric, and the
additive subgroup $I$ is stable under the involution and multiplication by
$N$. The two additional inclusions are
\[
 c I I \subseteq N I, \qquad c I a^{-1} I \subseteq N I.
\]
The second one, applied to $x$ and $ay$ in $I$, gives $cxy\in I$.
Doubling the corresponding inclusions gives `IsFrameOrderLevel.level`,
the two product conditions of `IsFrameCongruenceLevel` on $I$ itself.

Suppose $I$ is compact, $e$ is an idempotent preserving $I$, and $eN^n$
tends to zero. With continuous scalar action and a $T_1$ algebra,
`IsFrameOrderLevel.filtration` gives `IsFrameFiltrationAt` for
`framePowerFiltration`, whose terms are $J_n=eN^n I$. Compactness is
preserved by the scalar maps. For any nonzero $x$, the open set of pairs
$(r,y)$ with $ry\ne x$ contains $\{0\}\times I$. The tube lemma supplies a
neighborhood of zero whose scalars send all of $I$ away from $x$.
This proves separation. Since $e^2=e$, the two product estimates at
indices $n,m$ follow by multiplying the hypotheses by $eN^{n+m}$, giving
values in $J_{n+m+1}$. This construction derives the filtration conditions
directly from the defining estimates of `IsDeepFrameFiltration`.

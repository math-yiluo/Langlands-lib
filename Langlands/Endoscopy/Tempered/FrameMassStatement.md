# Stabilizer volumes in moving linear coordinates

`Langlands.Endoscopy.Tempered.FrameMassStatement` gives a criterion for
the two `IntersectionMass` formulas in `SectionSlicesStatement`. The
motivation is the square dilation used in the regular orbital comparison
of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, p. 189.

Let $F$ be a nonarchimedean local field with a complete nontrivial norm.
Let $G$ be a locally compact totally disconnected Hausdorff group with
Borel structure acting on a finite-dimensional normed $F$-space $Y$
(complete), commuting with scalars. Take orbital terms $N,T$ for the
same group measure, with points $x,X$ respectively. Fix a Borel additive
Haar measure $db$ on a finite-dimensional normed $F$-space $B$.

Let $e$ be a chart from a neighborhood of zero in $Y$ to an identity
neighborhood in $G$, taking zero to one, and intertwining the action with
conjugation whenever both arguments are in its source. Let $C_w:B\to Y$
be linear coordinates depending continuously on $w$ at $x$ in operator
norm, with $C_x$ injective. For $w$ near $x$ assume that for $z$ in the
source of $e$, $e(z)$ fixes $w$ exactly when $z$ is in the image of $C_w$.

For $s\in F^\times$ and $g_n\in G$ put $y_n=(s^2)^n(g_n^{-1}\cdot X)$.
Suppose $y_n\to x$ and eventually $g_n\cdot C_{y_n}(b)=C_X(L_n b)$
for all $b$, with linear automorphisms $L_n$ of $B$ satisfying
$\det L_n=(s^d)^n$. Assume that for every neighborhood $V$ of zero there
is a neighborhood $W$ of zero with $L_n W\subset V$ for all large $n$.

`OrbitTerm.FrameMass` at a point $w$ with coefficient $r$ means that
some left and right Haar measure on its stabilizer, compatible with the
given group and quotient measures, assigns mass $r\,db(S)$ to the part of
the stabilizer in $e(C_w(S))$ for all compact open $S$ in some fixed
neighborhood of zero. Masses are viewed as complex numbers. Suppose the
coefficients for $N,T$ are $r\ne0$ and $ar$ respectively.

Then for some compact open subgroup $K$ and $c\ne0$, the stabilizer
intersection mass for $N$ in $K$ equals $c$. For all large $n$ the
intersection mass for $T$ in $g_n K g_n^{-1}$ equals
$a(\operatorname{dilationRadius}(s)^d)^n c$.

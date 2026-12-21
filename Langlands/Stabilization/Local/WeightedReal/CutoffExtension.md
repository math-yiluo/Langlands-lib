# Extending a continuous linear form by a height cutoff

This is an analytic criterion derived from Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.2,
printed pp. 468–469. On p. 469 the description of zero neighborhoods in
$C^\infty_{ac}$ is followed by assertions of continuous extension for orbital
integrals and for weighted characters at a fixed height. The criterion below
isolates the test function argument that applies when a form is unchanged by
some height cutoff. It supplies no orbital integral or character and does not
assert that any particular form satisfies the criterion.

Use the real smooth manifolds $X,A$, test spaces $D(X),D(A)$ and topologies
of `Langlands.Stabilization.Local.WeightedReal.AlmostCompact`. Assume now that
$H:X\to A$ is smooth. Denote `almostCompact E V H` by $D_{ac}(X)$. For
$b\in D(A)$ let $T_b f(x)=b(H(x))f(x)$ as on p. 468. Smoothness makes every
compact test an almost compact test. `includeCompactTest` is this inclusion
$j:D(X)\to D_{ac}(X)$, and `multiplyByCutoff` is $M_b=T_b\circ j$. These
maps are complex linear. No measures or Fourier factors enter the cutoff.

`CutoffExtensionStatement` states that $j$ is continuous with dense image and
that for each continuous complex linear form $\ell$ on $D(X)$,
\[
 \bigl(\exists!\ L:D_{ac}(X)\to\mathbb C\text{ continuous linear},\quad
            L\circ j=\ell\bigr)
 \quad\Longleftrightarrow\quad
 \exists b\in D(A),\quad \ell\circ M_b=\ell.
\]
The reverse implication uses $L=\ell\circ T_b$. The forward implication
comes from the finite set of cutoffs controlling a neighborhood on which $L$
is bounded. Choosing a single test equal to one on the union of their supports
preserves every one of those coordinates. This equivalence is a consequence
of the product description on p. 469.

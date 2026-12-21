# A uniform denominator for upper endpoints of rational cells

`Langlands.Endoscopy.Weighted.Facet.endpointGrid` proves
[`EndpointGridStatement`](FacetEndpoint.md). For a finite family of rational
linear forms $A_i$ on $V$ and a distinguished index $t$, a single positive
integer $N$ works for every positive integer $e$ and every $x\in V$. The
maximum of $A_t$ on the closed cell of $x$ occurs at a vertex modulo the
common kernel and belongs to $(Ne)^{-1}\mathbb Z$. Points of the original
cell attain values arbitrarily close to this maximum.

The argument isolates the rational linear geometry of the endpoint in
Waldspurger, *Endoscopie et changement de caractéristique*, §2.4, pp. 20–22,
Lemmas 2.4.1 and 2.4.2 (`waldspurger-endoscopie-changement-caracteristique-preprint`,
SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
It uses every wall of the split grid. The prime-to-residue-characteristic
conclusions of those lemmas lie outside this statement.

## Reaching a vertex without decreasing the distinguished form

Call $i$ active at $y$ if $A_i(y)\in e^{-1}\mathbb Z$. Among points $y$
in the closed cell of $x$ with $A_t(y)\ge A_t(x)$, `dominatingVertex`
chooses one with an inclusion-maximal set of active indices. The point $x$
itself is eligible and there are only finitely many index sets.

Suppose a direction $w$ kills every active form but moves some cut.
Choose its sign so that $A_t(w)\ge 0$. For each moving cut, write
$a=A_i(y)$ and $v=A_i(w)$. The cut starts off the grid. If $v>0$, its
first wall is $u=\lceil ea\rceil/e$ by `upperWall`. If $v<0$, reflection
gives $u=-\lceil-ea\rceil/e$. In either case `firstWall` proves that
$d_i=(u-a)/v$ is positive and that $a+sv$ respects all the closed wall
inequalities for $0\le s\le d_i$.

`nextFace` takes the minimum $d$ of these finitely many positive times.
At $y+dw$ all previously active forms keep their values and a moving cut
becomes active. The point remains in the closed cell of $x$ since each
weak wall inequality propagates from $x$ to $y$ and then to $y+dw$.
Its distinguished value has not decreased. This contradicts maximality,
so every direction fixing the active forms lies in the common kernel.
This is precisely `IsVertex`.

## One denominator for all vertices

For every subset $S$ of indices such that $A_t$ belongs to the rational
span of the forms indexed by $S$, `spanDenominator` gives $n_S>0$ with

$$
  eA_i(y)\in\mathbb Z\quad(i\in S)
  \quad\Longrightarrow\quad n_S e A_t(y)\in\mathbb Z.
$$

The proof inducts on span membership. Generators and zero use denominator
one. Addition multiplies the two clearing denominators, and scaling by a
rational multiplies the clearing denominator by that rational's reduced
denominator. Thus each $n_S$ is independent of $e$ and $y$.

At a vertex the active indices $S$ satisfy
$\bigcap_{i\in S}\ker A_i\subseteq\ker A_t$.
Mathlib's `mem_span_of_iInf_ker_le_ker` gives the required span membership
using finiteness of $S$, with no dimension hypothesis on $V$. Consequently
`vertexGrid` can take $N$ to be the product of the $n_S$ over all eligible
subsets. For each vertex one of these factors already clears its value.

## Maximization and approximation

The vertices in the closed cell of $x$ form a nonempty family. Their
$A_t$ values are bounded above by $\lceil eA_t(x)\rceil/e$. After scaling
by $Ne$ the values are integers, so `gridMaximum` applies
`Int.exists_greatest_of_bdd` to obtain a maximizing vertex $y$. Every point
$z$ of the closed cell has a dominating vertex in its own closed cell,
which is contained in the original closed cell by transitivity. Thus
$A_t(z)\le A_t(y)$ for every such $z$.

For rational $0<s\le 1$, `interpolate` places $w=sx+(1-s)y$ in the same
cell as $x$. Weak wall inequalities hold at both endpoints, and each strict
comparison at $x$ remains strict at $w$ because $s>0$. Given $b<A_t(y)$,
`approximate` uses $x$ itself if $b<A_t(x)$. Otherwise choose

$$
  0<s<\frac{A_t(y)-b}{A_t(y)-A_t(x)}\le 1.
$$

Then $A_t(w)>b$, as required even when $y$ is on the boundary.

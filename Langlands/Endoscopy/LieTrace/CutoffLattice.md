# Counting height fibers of the truncation weight

`CutoffLatticeStatement` concerns the relative cutoff of Arthur,
*A local trace formula* (1991), p. 21, (3.5), and the growth estimate
on p. 31, (4.8). Its counting formula isolates the passage to the height
lattice on pp. 38–39 and 43. The uniform estimate below uses an additional
subadditive length hypothesis. It applies in particular to rank zero.

Let $\Gamma$ be a second countable locally compact Hausdorff group with
closed subgroups $A\le T\le\Gamma$ and $A$ central in $\Gamma$. Take
Haar measure on $\Gamma$ and orbit measures for $A$ and $T$ in $\Gamma$
and for $A$ in $T$, as in [OrbitStages](OrbitStages.md). In particular the
subgroup Haar measures are right invariant, the quotient measures are
compatible, and the two Haar measures on $A$ agree. Denote the measure on
$Q=A\backslash T$ by $dr$. Let $H:Q\to\mathbb Z^d$ be surjective,
additive on products of representatives and have compact zero fiber of
mass $c$.

For a set $U\subset A\backslash\Gamma$ suppose that $b$ is a real
continuous compactly supported function on $\Gamma$ whose $A$-average
is $\mathbf 1_U$. Write

$$
w(x,y)=\int_T b(x^{-1}t y)\,dt
$$

for `torusWeight` at $(Tx,Ty)$. For any $x,y\in\Gamma$ and finite
$S\subset\mathbb Z^d$, if $Ax^{-1}ty\in U$ is equivalent to $H(At)\in S$
for every $t\in T$, then $w(x,y)=\#S\cdot c$. This criterion leaves the
geometric identification of the selected fibers to the specific cutoff.

For the bound, let $L:\Gamma\to\mathbb N$ satisfy
$L(gk)\le L(g)+L(k)$ and $|H(At)_i|\le L(t)$ for all $t\in T$ and every
coordinate $i$. Suppose $N\in\mathbb N$ bounds both $L(g)$ and $L(g^{-1})$
for every $g$ with $Ag\in U$. Then for all $x,y$,

$$
0\le w(x,y)\le (4N+1)^d c.
$$

This part allows the cutoff to meet individual fibers only partially.

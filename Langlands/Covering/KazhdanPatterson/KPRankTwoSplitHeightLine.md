# The diagonal height line for GL₂

Fix the standard diagonal torus and the upper triangular minimal parabolic
over a number field. For Iwasawa data with bijective restriction on real
characters, `splitHeight` is the normalized simple-root height $z$ in the
direction of the simple coroot. Here the root evaluates to $2$ on that
coroot. Write $w$ for `splitSwap`, the rational permutation matrix
interchanging the basis vectors. The function
$$
W(x)=z(x)+z(wx)
$$
is `splitWeight`. It is continuous and invariant under left translation by
all adelic diagonal matrices.

Indeed the point of the split torus with idèle coordinates $u_0,u_1$ maps
to the diagonal matrix with those entries. The character lattice coordinates
of the simple root are $(1,-1)$, so evaluating its monomial gives
$u_0 u_1^{-1}$. The Iwasawa height translation formula for the torus gives
`cutoffCoordinate_diagonal`,
$$
z(\operatorname{diag}(u_0,u_1)x)
 =\tfrac12(\log|u_0|-\log|u_1|)+z(x).
$$
Commuting $w$ past the diagonal interchanges the two entries, cancelling
this increment in the sum. Continuity follows from that of the height.

Let $s(t)$ be the positive idèle given by the section of the norm at $e^t$.
The continuous line `splitAxis` consists of $a(t)=\operatorname{diag}(s(t),s(-t))$
in the determinant-norm-one group. Multiplicativity of the section gives
$a(t+s)=a(t)a(s)$, and the height increments for $a(t)x$ and $wa(t)x$ are
$t$ and $-t$ respectively. With the matrix points transported to scheme
points, `splitAxis_interval` gives, for $R$ sufficiently large uniformly on
a compact set of base points $x$,
$$
\{t : a(t)x\text{ satisfies the height cutoff at }R\alpha^\vee\}
 = [z(wx)-R,R-z(x)]
$$
with Lebesgue measure $2R-W(x)$. The proof uses the common cusp height from
Siegel reduction and the general interval calculation in
`KPRankTwoSplitHeightInterval`. The formula measures the split direction
before integration over the remaining torus coordinates.

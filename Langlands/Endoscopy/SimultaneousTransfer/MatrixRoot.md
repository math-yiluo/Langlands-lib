# Bounding conjugates from their powers

This is an elementary matrix estimate for the compactness argument in
regular orbital integrals. Its intended use is on a torus in a twisted
centralizer, in studying the matching sums of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.4 pp. 34–35
and I.4.11 pp. 95–96 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The estimate is derived here by extending [matrix interpolation](MatrixRecovery.md).

Suppose $A$ is a continuous family in $\mathrm{GL}_n(K)$, indexed by a
locally compact space, with $A(p)=1$. The field $K$ is Hausdorff of
characteristic zero with continuous ring operations and continuous
inversion off zero. Fix $m>0$ and a compact set $C$ in the matrix group.
`compact_conj_root` gives a compact set $D$ such that for $w$ near $p$
with $A(w)$ and its inverse diagonal,

$$X^{-1} A(w)^m X\in C\quad\Longrightarrow\quad X^{-1} A(w) X\in D.$$

The divided difference `powerSlope` is
$L(x,y)=\sum_{k=0}^{m-1}x^k y^{m-1-k}$. It satisfies
$L(x,y)(x-y)=x^m-y^m$ and $L(1,1)=m$. Shrink to a compact neighborhood
on which all $L(z_j,z_i)$ are nonzero for the diagonal entries $z_i$ of
$A(w)$. This allows repeated entries.

The proof constructs a continuous matrix formula from the diagonal
of powers $b_j=z_j^m$ using the intertwining identity `Recover`.
Suppose its current output entries $d_j$ equal $z_j$ on a set of indices.
To include index $i$, form $e_j=L(d_j,z_i)$. Compute a reciprocal $r$
only on the old set by starting at zero and successively replacing
$r$ by $r+(1-re)/e_k$ for each old index $k$. This preserves each correct
entry and uses only the nonzero scalars $e_k=L(z_k,z_i)$. Now use
$z_i+r(b-z_i^m)$ as the new formula. It agrees with $z_j$ on the old
set by the divided difference identity and gives $z_i$ at $i$.

The image of the compact parameter neighborhood times the underlying
matrices in $C$ controls the recovered conjugates. Apply the argument
to the inverse family as well and use the closed embedding of the unit
group by the matrix and its inverse. Finally `compact_conj_power_mul`
allows $A(w)^m S$ in place of $A(w)^m$ for fixed diagonal $S$ with
diagonal inverse. First use `compact_conj` on this product to bound
$X^{-1} S X$, then multiply by its inverse and apply `compact_conj_root`.

# Detecting centrality on the simply connected torus

`dualModelCentre` proves `DualModelCentreStatement`. This gives the central
ambiguity in the lift of a torus character used to compare data in Kottwitz,
*Stable trace formula: elliptic singular terms* (1986), Lemma 9.7, pp. 396–397.
The following matrix argument derives the criterion from the hypotheses of
`DualModel`. The implication from centrality is `toScDual_eq_one_of_central`
in `RegularTransferReduction`.

For the converse, put $Y=X_*(T)$ over the algebraic closure and write $j$ for
the dual embedding. In a diagonalizing basis, conjugation by $j(z)$ acts on
entry $(i,k)$ by $z(w_i-w_k)$, where the $w_i$ belong to $Y$. The dual group
is closed by algebraicity. Consider its **real** Lie algebra in the matrix
algebra. If an entry of a Lie algebra vector is nonzero, we can obtain a
weight vector in this Lie algebra retaining that nonzero entry.
Indeed, to erase an entry of a different weight, choose an integral linear
functional $f$ separating the two weights, using freeness of $Y$. Take the
torus point $v(y)=2^{f(y)}$. Subtract from the conjugate by $j(v)$ the
original matrix times the eigenvalue of the unwanted entry. This eigenvalue
is real, so the difference belongs to the Lie algebra. The chosen entry
stays nonzero and zero entries stay zero. Finite induction gives `exists_weight`.

Suppose such a vector $X\ne0$ has nonzero weight $x$. Evaluation at $x$
attains every nonzero complex scalar by extracting roots in $\mathbb C^\times$
after choosing $f$ with $f(x)\ne0$. In particular, a single conjugation sends
$X$ to $2X$. If every $X^k$ were nonzero, the same linear operator would have
infinitely many eigenvalues $2^k$. Thus $X$ is nilpotent.

Now $u(t)=\exp(tX)$ has polynomial entries by truncating the exponential
series. It is additive into the matrix group because multiples of $X$
commute. For $t\ne0$, $tX$ belongs to the real Lie algebra by conjugation,
so $u(t)$ belongs to the group, as does $u(0)=1$. Conjugation by $j(z)$
sends $u(t)$ to $u(z(x)t)$. Consequently, $u(r)=u(s)$ implies
$u(tr)=u(ts)$ for all complex $t$. Differentiating at zero gives $rX=sX$,
hence $r=s$. This verifies every condition of `IsDualRoot` in `root_of_weight`.

The root identification in `IsDualEmbedding` makes each such nonzero weight
a geometric coroot. By `Choice.corootImage_eq_corootSpan`, a character with
trivial restriction to the simply connected torus takes value one on every
such weight. It also takes value one on the zero weight. Thus conjugation
fixes every Lie algebra matrix entry and hence every exponential. The
connectedness of the dual group now gives centrality by
`LinearLieGroup.commute_of_forall_commute_expUnit`.

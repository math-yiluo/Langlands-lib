# Bounding independent directions by the Lie defect

`Langlands.Ngo.Local.DiscFlagDirectionsStatement` states a linear estimate
motivated by the fixed flags in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.7, pp. 46–47. It combines the adjoint pairing, lattice index
and toral reduction estimates. It does not assert a dimension theorem
for a scheme.

Work in finite Lie coordinates of dimension $n$ for a pinned group in
good characteristic with an action representing the adjoint action and a
characteristic map. There is a perfect symmetric form $S$ over the ground
field preserved by the adjoint representation over every algebra, with
skew-adjoint differential. Fix an algebraically closed coefficient field $K$,
write $O=K[[t]]$ and take an integral Lie vector $Y$ over an arc $a$ with
nonzero discriminant. Assume finiteness of the cameral algebra and a free
cameral lift. Use a toral vector with the given lift's coordinates and a
conjugation carrying it to $Y$ over the separable closure of $K((t))$.
Write $A$ for the adjoint differential at $Y$ and $B$ for $S$ over $O$.

Let $I$ be the inverse image in $O^n$ of a subspace of codimension $N$
in $K^n$, with $n=\operatorname{rank}(T)+2N$. For a submodule
$t^h I\subseteq U\subseteq O^n$, suppose that

* $u^t B A v$ belongs to $t^{2h+1}O$ for all $u,v\in U$,
* each $u\in U$ killed by $A$ becomes $t^h$ times a conjugate, by the
  specified conjugation, of a toral vector over the integral closure of $O$.

Then every $K$-linear family of $s$ directions in $U$ independent modulo
$t^h I$ satisfies $s\leq\delta$, where $\delta$ is the Lie defect of the
extended arc. The hypotheses separate this estimate from the construction
of such a family using the geometry of flags.

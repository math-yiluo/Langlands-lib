# Equisingularity by avoidance of the spectrum

`Langlands.Endoscopy.Weighted.shiftCentralizer` proves
`ShiftCentralizerStatement` for the weight and representative laws in
[ShiftCentralizer](ShiftCentralizer.md). For each class $c$ it gives a
neighborhood of $1$ in $(F^\times)^I$ on which every translate in general
position is equisingular. The neighborhood can depend on $c$. General
position here means $\alpha(a)\ne 1$ for every $\alpha\in S$. No density
assumption on these points is needed.

This is the geometric step for a single class in the general-position
argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.4.8, p. 309. The containment criterion for the connected
centralizer is in II.1.2(1), p. 185. For an endoscopic element, II.2.6,
pp. 267–268, tests equisingularity on the geometric class corresponding to
its semisimple part. The proof below takes the comparison of representatives
and the weight maps as hypotheses.

## Avoiding the exceptional values

Fix $c$ and let $T=d y(c)$ act on $\operatorname{Lie}(G)$ over $K$.
By `Lie.finiteDimensional_lieKernel` and `Module.End.finite_spectrum`,
$B=\operatorname{Spec}_K(T)$ is finite. Write $\iota:F\to K$ for the
field embedding. The map
$$
f:F^\times\longrightarrow K,\qquad u\longmapsto \iota(u)^{-1}
$$
is injective. Thus $f^{-1}(B)\setminus\{1\}$ is finite and closed in
$F^\times$. Its complement is an open neighborhood of $1$.

In `avoid_inverse_values`, each character $\alpha$ takes $1$ to $1$ and
is continuous as a finite product of integer powers of coordinates.
Intersecting the inverse images of this neighborhood for the finitely many
$\alpha\in S$ ensures that $\iota(\alpha(a))^{-1}\notin B$ whenever
$\alpha(a)\ne 1$. This argument uses no topology on $K$.

## The fixed vectors

Intersect this neighborhood with the one from `ShiftRepresentatives` for
$c$. Take $a$ there in general position, and let $X$ be fixed by
$d y(\sigma(a,c))$. The supplied linear equivalence $e$ gives
$$
eX=d z(a)\,T(eX).
$$
For each $\alpha\in S$ put $v=P_\alpha(eX)$. The two intertwining laws in
`ShiftWeights` give
$$
v=\iota(\alpha(a))\,T(v).
$$
The scalar is nonzero. If $v\ne 0$, then $v$ is an eigenvector of $T$ with
eigenvalue $\iota(\alpha(a))^{-1}$. This contradicts the spectral exclusion.
Thus every $P_\alpha$ kills $eX$. By the joint kernel condition $eX$ lies
in $\operatorname{Lie}(M)$, and the equivalence of membership under $e$
puts $X$ there too. Now `equisingular_of_fixed` gives containment of the
neutral component of the fixed subgroup in $M$ on all test schemes.

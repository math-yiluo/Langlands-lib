# Descent and Fourier expansion on an induced orbit

The theorem `Langlands.Stabilization.Local.WeightedPadic.descent` proves
[`DescentStatement`](Descent.md). It gives the scalar descent identity of
Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§5.4(iv), p. 126, under the chamber and continuity hypotheses. It also
constructs the series and the jointly injective height projections used
in the argument for §6.4 (8), pp. 134–135, assuming the specified height
maps, torus smoothness and finite projected supports.

## From chamber germs to all torus parameters

Fix $\nu\in S$. The germ supplied by `ChamberValues` gives the induced
weight $J(F.\mathrm{induce}\,\nu)$. The descent clause of `leviWeights`
computes a weight of the same induced family by summing the face weights
selected by $\xi$. The two limits agree by `HasWeight.unique` for the
Levi space $b$. Reindex the sum by the subtype of `leviSpaces R a`. If
the real determinant factor vanishes, its summand is zero. Otherwise
`ChamberValues` identifies the face weight with $K_L(\nu)$. Thus, writing
$d_L$ for the complex image of the factor, we have
$$
J(F.\mathrm{induce}\,\nu)=\sum_L d_L K_L(\nu).
$$
Both sides are continuous, the right side by finite summation. The
identity extends to the closure of $S$, which is the entire torus.

## Joint injectivity of the projections

Let $z=\texttt{centralSpace}\ R$ and suppose $d_L\ne 0$. Both $b$ and
$L$ contain $z$. Since $b\subseteq a$, `dDescent_ne_zero_iff` makes the
orthogonal projection
$$
a\cap L^\perp\longrightarrow b\cap z^\perp
$$
bijective. In `transverse`, if $x,y$ have the same images under both
$q$ and $q'_L$, their difference lies in both kernels. By
`HeightProjections`, $Y(x-y)$ belongs to $a\cap L^\perp$ and is
orthogonal to $b$. Its projection is therefore zero. Injectivity of the
projection and then of $Y$ gives $x=y$.

## Fourier inversion and the finite index set

For each $L$, let $c_L(y)$ be `torusCoefficient` of $K_L$ at $y$ with
respect to the given Haar probability measure. The analysis clause of
`fourierSeries` for the full lattice of $F$ gives rapid decrease and
$\mathrm{series}(c_L)=K_L$. The synthesis clause gives summability of
$\mathrm{phase}(y,0)c_L(y)$ over the lattice. By `summable_norm_iff`
for the finite-dimensional real normed space $\mathbb C$, the norms
are summable. Each phase has norm one, so $\sum_y\lVert c_L(y)\rVert$
converges. This holds even when $d_L=0$.

Substituting the inversion formula in the scalar identity and commuting
the two complex factors in each Fourier term gives
$$
J(F.\mathrm{induce}\,\nu)=\sum_L d_L\sum_y c_L(y)\,\mathrm{phase}(y,\nu).
$$
Finally `makeSeries` uses $q'_L(\operatorname{supp} c_L)$ as the finite
window for each contributing index and the empty window for the others.
It transports all the data along the inverse of `Fintype.equivFin` and
reindexes the outer sum by the same equivalence. This supplies a witness
of `F.DescentSeries J` while retaining a separate target group for each
second projection.

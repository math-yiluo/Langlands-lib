# The adjacent wall coefficient from the extremal orbit limit

Arthur, *The local behaviour of weighted orbital integrals*, §3, (3.2)–(3.4),
pp. 237–238, characterizes the coefficient of an indivisible root by the
order needed to obtain a nonzero limit on the unipotent orbit with its
radical. `WallNormalizationStatement` compares the vector form of this
criterion with the [graded pole order](GradedOrder.md). It uses the
[refinement of the coefficients](RootRefinement.md) in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.3(1),
II.1.4(1)–(2) and II.1.5, pp. 189–196.

## Change of representative

Let $F$ be a nonarchimedean local field of characteristic zero. Let $a\in F$
be the value of the character used in the displacement, approaching one
through values different from one. In `GradedOrbit`, an orbit point $p$
provides a radical coordinate $z(p)$ at a fixed representative and a
continuous invertible linear map $T_p$ on the vector space. The coordinates
range over all of $F^n$. For each $p$, sufficiently close to one there is
$b$ with
$$
  Δ(a-1,b)=z(p),\qquad w(p,a)=T_p(f(b)).
$$
Here $Δ$ is the displacement of the graded law and $f$ is a finite vector
of polynomials nonzero at the origin. The parameter $b$ can depend on $a$.
The geometric interpretation uses conjugation of the unipotent representative
and the corresponding change of vector coordinates. These identities and
the range of $z$ are explicit hypotheses.

`OrbitOrder w k` says that the vector $(a-a^{-1})^k w(p,a)$ has a limit at
every $p$ and these limits are nonzero at some $p$. For natural $k$ this is
equivalent to $k=\operatorname{poleOrder}(f)$. Indeed the pole identity
and [symmetric factor limit](RankOneLimit.md) give the limit with this
order. The leading vector has a nonzero polynomial coordinate. Surjectivity
of $z$ and injectivity of $T_p$ give nonvanishing somewhere. Two different
orders cannot work since the excess positive power tends to zero.

## Wall sum

`DescendedCoefficients` uses the split recursion, exact restriction and
common orbit comparisons on a torus over a field $L$. The comparison field
can differ from $F$. The two sets of data are linked by the same base
Arthur vector $x_j$. For a wall vector $y$ and a weight $λ$ assume
$λ(y)\ne 0$, $x_j\in\mathbb R y$, and $λ(x_j)$ is a natural order satisfying
Arthur's orbit criterion above. Then the coefficients $ρ_0$ on the base
roots with direction $s(a)=j$ satisfy
$$
  \sum_{s(a)=j}ρ_0(a)=\frac{\operatorname{poleOrder}(f)}{λ(y)}y.
$$
Indeed the sum is $x_j$ by II.1.4(2), and its pairing determines its
scalar on the given line. This is the normalization in `IwasawaBlocks`
when the labels of the entering roots are that fiber and their vectors
are the stated coefficients. In the orientation used there $λ(y)<0$.

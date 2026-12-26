# Support of a raw weighted row over a clopen set

`ClopenWeightedSupportStatement` is a consequence of the point limit and
its extension in the Library model. The local formulas motivating it are
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2(2), pp. 185–186, and II.1.5(1), pp. 194–196, including the extension
by linearity on p. 196. The result supplies a support input for the ordinary
weighted germ construction. It uses no stabilization result.

Fix a characteristic-zero nonarchimedean local field, a source Levi $M$
in $X$ with chart $j$, and `InvariantInputs` with raw distribution $J$.
Let $P$ be a continuous parameter on the points of $M$ constant on rational
twisted conjugacy classes. Let $V$ be clopen in its target. A geometric
input $x$ is supported over $V$ if it annihilates the orbital classes of
all compact tests zero on $P^{-1}(V)$. For such $x$ the assertion is

$$ f(g^{-1}j(y)\alpha_X(g)) = 0 \quad
 (P(y)\in V,\ g\in X(F)) \quad\Longrightarrow\quad J(x)(f)=0. $$

Here the displayed action is the rational twisted conjugation of
`rationalTwist`. With identity twists and trivial character this gives
the ordinary assertion. For example, if an ambient orbit parameter $Q$
satisfies $Q(j(y))=b(P(y))$, it suffices that $f$ vanish over $b(V)$.

The hypothesis `PointExpansion` specifies the support control needed for
the linear extension. For each finite union of orbits, or subset thereof,
carrying an input, that input is in the span of generators whose $J$ values
are limits of point sums based in the closure of that set. Each generator
uses one point model and one family of coefficients for all tests. The
model `PointPerturbation` uses the prescribed Levi chart, the source Haar
measure and character, a quotient measure for the point centralizer and
the square-root discriminant of the perturbed semisimple part. The approach
to the identity off the root walls is nontrivial. The assertion assumes
these data and the limits. It neither fixes the correction coefficients
nor deduces the support control from linearity alone.

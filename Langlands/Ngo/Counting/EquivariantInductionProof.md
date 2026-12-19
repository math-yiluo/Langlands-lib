# Equivariant induction with twisted fixed points

`Langlands.Ngo.Counting.equivariantInduction` proves
[`EquivariantInductionStatement`](EquivariantInduction.md). Fix a finite
field $k$, a smooth commutative group scheme $G$ over $k$ and a property
$P$ of finite type $k$-schemes with a $G$-action. The two hypotheses are
that $P$ holds on separated schemes and that it passes from the two pieces
of the specified equivariant decomposition to the whole scheme.

## Twisted points of the two pieces

Let $j:U\to Y$ be an equivariant open immersion and $i:Z\to Y$ an
equivariant closed immersion with complementary image. For a geometric
point $p$ of $G$ and $n\in\mathbb N$, write
$$
D_Y(p,n)=\{x\in Y(\bar k)\mid p\cdot\sigma^n(x)=x\},
$$
where $\sigma$ is geometric Frobenius. For either immersion $f:W\to Y$,
`frobenius_comp` proves $\sigma^n(fx)=f(\sigma^n x)$ by induction on $n$.
One application of Frobenius precomposes the point with a map of
$\operatorname{Spec}\bar k$, so the successor step uses associativity of
composition. Equivariance on this test scheme and cancellation of the
monomorphism $f$ give `twist_comp_iff`,
$$
p\cdot\sigma^n(fx)=fx\quad\Longleftrightarrow\quad p\cdot\sigma^n(x)=x.
$$

Every geometric point factors through one of the two immersions.
`factor_point` uses `IsOpenImmersion.lift` when the image is in the open.
Otherwise the image lies in the closed complement because the test scheme
has only one point. The test scheme is reduced, so
`FiniteIndexTransfer.exists_lift_of_range_subset` supplies a lift through
$i$. Each lift is over $k$ by the base equation for the original point.

Consequently the map
$$
D_U(p,n)\sqcup D_Z(p,n)\longrightarrow D_Y(p,n)
$$
given by postcomposition with $j$ and $i$ is surjective. Monicity gives
injectivity on each summand. Evaluating at the unique point of
$\operatorname{Spec}\bar k$ rules out equality across summands because
the two images are disjoint. `twist_partition` turns this very map into an
equivalence, so its formulas on both summands hold by definition. This
works also at $n=0$ and uses no finiteness of the solution sets.

## Noetherian induction

Fix the original scheme $X$. It is locally Noetherian and quasi-compact,
so strict inclusion of closed subsets of its space is well founded.
For a closed subset $D$ the induction assertion ranges over all finite type
$k$-schemes $Y$ with a closed immersion $e:Y\to X$ of underlying schemes
having image $D$. It asserts $P$ for every action on $Y$. The immersion
serves only to measure the image, so it requires no compatibility with an
action. The identity of $X$ recovers the desired conclusion at $D=X$.

If $Y$ is empty, its structure map is an open immersion, hence separated.
Otherwise `stableSeparatedOpen_spec` gives a separated dense open $U$ of
$Y$. It is nonempty, and its inclusion is quasi-compact since $Y$ is
locally Noetherian. Take the closed subscheme $Z$ given by the vanishing
ideal of the complement. The lemmas of `ReducedSubscheme` give reducedness
and identify its image with $Y\setminus U$. Both pieces are of finite type
over $k$.

The invariance from `SchemeAction.separatedCut` gives the action
`SchemeAction.onInvariantOpen` on $U$. The second part of
`separatedCut` uses smoothness of $G$ to give an action on $Z$.
Both inclusions are equivariant on all test schemes. A point of $U$ has
image under $e$ outside $e(Z)$ by injectivity of $e$, so `smaller` gives
$e(Z)\subsetneq D$. The induction hypothesis therefore applies to $Z$,
while separatedness handles $U$. The second hypothesis on $P$ now applies
with these two actions and the equivalences from `twist_partition`.

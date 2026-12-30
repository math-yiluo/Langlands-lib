# Polynomial bounds for the centralizer mass of matrix height balls

`Langlands.Endoscopy.LieKernel.torusHeightBallVolume` proves
`TorusHeightBallVolumeStatement`. The proof combines a compact cover of
the centralizer with inverse-power summability for the ambient matrix height.

## A compact cover of a torus

Let $T$ be a torus over the local field $F$ and $i:S\to T$ its split
component. The entire group $T(F)$ is central. The compact remainder theorem
`exists_isCompact_rationalSplitCenter_remainder` therefore gives a compact
set $B\subset T(F)$ with $T(F)=B\,i(S(F))$.

For $a\in S(F)$, `RenardCartan.exists_rationalCharacterValuation_map_eq`
gives a cocharacter $y$ of $S$ such that the uniformizer point
$u_y=i(y(\varpi))$ has the same rational character valuations in $T$ as
$i(a)$. Hence $u_y^{-1}i(a)$ belongs to the common norm kernel $K$ of
the rational characters of $T$, compact by `torusNormKernelCompactness`.
Commutativity gives
$$
 b\,i(a)=u_y\bigl(b\,u_y^{-1}i(a)\bigr)\in u_y BK
 \qquad (b\in B).
$$
This proves `HeightBall.torusCover` with $C=BK$.

## Application to the stabilizer

For regular $x$, choose a maximal torus $j:T\to G$ representing the
centralizer. The result `RationalLie.stabilizerStatement` gives a topological
group isomorphism $e:T(F)\to G(F)_x$ whose ambient map is $j$ on rational
points. Transporting the cover gives translates of $e(C)$ with centers
$p_y=e(u_y)$.

For the given closed matrix representation $\rho$ let $b$ be its
`rationalHeight` restricted to $G(F)_x$. The inclusion $j\circ i$ is a
closed embedding of a split torus. Applying
`exists_summable_rationalHeight_uniformizerPowers` to that inclusion and
$\rho$ gives $d\in\mathbb N$ such that
$\sum_y(1+b(p_y))^{-d}$ converges. This uses the identity between the
ambient images of $p_y$ and the uniformizer points for $j\circ i$.

The height is continuous, nonnegative, symmetric under inversion and
subadditive. Applying `HeightBall.volume` on the stabilizer gives
$dt\{t:b(t)\le N\}\le A(N+1)^d$ for all $N\ge0$ with one $A>0$.
The measure throughout this application is the given $dt$ on the stabilizer.

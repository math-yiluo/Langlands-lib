# Analytic compact blocks from adjacent chambers

`GalleryBlocksStatement` starts with a representation $\tau$ of a group
$K$ on a complex inner product space $V$. Its finite vectors form a
semisimple module over the group algebra. Assume that the isotypic
projections $p_i$ form an `IsBlockFamily` and admit continuous extensions
$\ell_i$ from $V$ to their finite-dimensional ranges.

Let $\Phi$ be a root set, $a$ a subspace and $D$ a dense subset of the
real spectral space $a^*$. For each chamber $S$ use a target representation
$\pi_S$ and a fixed equivariant isometric identification $L_S$ from $V$.
Suppose maps $T_S(x)$ are given on $D$ with the following properties.

* In one chamber $P$ they equal $L_P$ throughout $D$.
* For adjacent $S,R$ along $v$, an equivariant unitary family $A(s)$ from
  the picture of $R$ to that of $S$ is given on the entire real line. It
  is real analytic on each finite vector for $\pi_R$. On $D$ one has
  $T_S(x)u=A(x(v))T_R(x)u$ for every $u$.

Then on every isotypic block there are unitary automorphisms $N_{i,S}(x)$
for all real parameters. They vary real analytically on each input and
$L_S N_{i,S}(x)u=T_S(x)u$ for $x\in D$, using the inclusions of the block
into $V$. The ratio $N_{i,S}(x) N_{i,R}(x)^{-1}$ depends only on $x(v)$
for every adjacent pair, including outside $D$. The values assigned to
$T$ off $D$ play no role. The given maps on $D$ encode compatibility of
the different products of wall maps.

This is a deduction from the geometry of `GMFamily` and the isotypic
projections of `KFiniteDual`. It supplies the `RankOneTransitions` and
analyticity inputs for `continuedWeight` from one-variable wall formulas
of the kind provided by `WallUnitaryStatement`. The application is the
construction of the twisted weighted character in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, volume I, V.1.2,
pp. 468–471.

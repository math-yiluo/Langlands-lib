# Proof of the filtration for the orbit polynomial

`raoGrading` proves [`RaoGradingStatement`](RaoGrading.md), the
filtration criterion used in the shift argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.5,
pp. 194–195. The linear algebra is done first for an abstract graded Lie
algebra, in the namespace `RaoGrading`. The result is then specialised
to the weight spaces of a cocharacter, and the two orbit assertions
follow from the [triangular orbit theorem](TriangularOrbitProof.md).

## Abstract graded Lie algebras

Let $L$ be a Lie algebra over a field $F$ and $E:\mathbb Z\to$
subspaces of $L$. Suppose $h\in L$ satisfies $y\in E_n$ if and only if
$[h,y]=ny$. Write $W_n=\sum_{m\ge n}E_m$ (`filt`).

- `bracket_mem`: $[E_p,E_q]\subseteq E_{p+q}$, by the Leibniz rule for
  $\operatorname{ad}h$. `bracket_mem_filt` deduces
  $[W_n,W_m]\subseteq W_{n+m}$, taking one argument at a time and using
  that the bracket is linear in each.
- `pair_eq_zero`: for an invariant bilinear form $\beta$ in
  characteristic zero, $\beta(E_a,E_b)=0$ unless $a+b=0$. Invariance at
  $h$ gives $(a+b)\beta(x,y)=0$. `pair_eq_zero_of_iSup` extends this to
  sums of weight spaces whose weights never add to zero.
- `orthogonal_filt`: if the $E_n$ span $L$ and $\beta$ is
  nondegenerate, then $W_n^\perp=W_{1-n}$. The inclusion
  $W_{1-n}\subseteq W_n^\perp$ is the previous item, since $a\ge n$ and
  $b\ge 1-n$ give $a+b\ge1$. Conversely write $y\in W_n^\perp$ as
  $a+b$ with $b\in W_{1-n}$ and $a$ a sum of weights below $1-n$.
  Then $a\in W_n^\perp$. Weights below $n$ pair trivially with $a$
  because no two weights add to zero. So $a$ is orthogonal to all of
  $L$ and is zero by nondegeneracy (`top_le_sup` gives the two
  splittings of $L$ used here).
- `proj` is the projection to $E_n$ for the direct sum decomposition
  (`weightComponentProjection`). If $X\in E_2$ then
  $[X,\pi_n v]=\pi_{n+2}[X,v]$ (`lie_proj`). If $y\in E_d$ and $\beta$
  is invariant then $\beta(v,y)=\beta(\pi_{-d}v,y)$ (`pair_proj`). Both
  are checked on each $E_m$ and extended by linearity.

`exists_lie_eq` is the surjectivity step. Suppose $L$ is
finite-dimensional, the $E_n$ are independent and span $L$, and $\beta$
is invariant and nondegenerate. Suppose $(h,X,Y)$ is an
$\mathfrak{sl}_2$-triple for some $Y$, or $X=h=0$. Then every
$y\in E_d$ with $d\ge1$ equals $[X,z]$ for some $z\in E_{d-2}$.

- In the zero case $E_d=0$ for $d\neq0$ and $z=0$ works.
- Otherwise $X\in E_2$. A nonzero $z\in E_m$ with $m<0$ and $[X,z]=0$
  would be a primitive vector of weight $m$. By
  `IsSl2Triple.HasPrimitiveVectorWith.exists_nat` its weight is a
  natural number, which is false. So $[X,-]$ is injective on negative
  weights.
- Put $T=\operatorname{ad}X$. Invariance gives
  $\operatorname{im}T\subseteq(\ker T)^\perp$. Rank–nullity and
  $\dim(\ker T)^\perp=\dim L-\dim\ker T$ make the two spaces equal.
- For $k\in\ker T$, $\beta(k,y)=\beta(\pi_{-d}k,y)$, and
  $[X,\pi_{-d}k]=\pi_{2-d}[X,k]=0$. Injectivity gives $\pi_{-d}k=0$.
  So $y\in(\ker T)^\perp=\operatorname{im}T$, say $y=[X,w]$. Then
  $z=\pi_{d-2}w$ satisfies $[X,z]=\pi_d y=y$.

`image_filt`: for $n\ge-1$ the image of $W_n$ under $[X,-]$ is
$W_{n+2}$. One inclusion is `bracket_mem_filt` with $X\in W_2$. For the
other, every $y\in E_d$ with $d\ge n+2\ge1$ is $[X,z]$ with
$z\in E_{d-2}\subseteq W_n$.

## The cocharacter grading

`raoGrading` takes $E_n$ to be the weight space of the $n$-th power
character for $\chi$ and $h=d\chi(1)$
(`Lie.cocharacterLieVector`). Then $W_n$ is
`RationalLie.weightsFrom χ n` by definition. The hypotheses of the
abstract part come from the Library:

- `Lie.mem_weightSpace_powerHom_iff`: in characteristic zero, the
  weight spaces are the integer eigenspaces of $\operatorname{ad}h$.
- `Lie.iSup_weightSpace_powerHom_eq_top`: the weight spaces span the
  Lie algebra.
- `RaoGrading.independent`: the weight spaces are independent, by the
  split torus decomposition `isInternal_weightSpace_of_isSplitTorus` and
  injectivity of `Gm.powerHom`.
- `Lie.finite_lieKernel_of_smooth`: the Lie algebra is
  finite-dimensional.

The first four conclusions are then $X\in E_2$ (from
`IsSl2Triple.lie_h_e_smul`, or $X=0$), `orthogonal_filt`,
`bracket_mem_filt` and `image_filt`. The proof does not use the
symmetry of $\beta$.

## Rational orbits

For $y\in W_3$ the proof applies
`RationalLie.triangularOrbit_of_graded` with the identity group map
$G\to G$ and the whole Lie algebra as the graded subspace. Its exactness
hypothesis asks for $z$ of weight $i$ with $[z,X]=y$ for $y$ of weight
$i+2$ and $i\ge1$. This is `exists_lie_eq` applied to $-y$.
`targetMapLinear_id` and the composition of rational points with the
identity remove the identity map from the result. This gives
$u\in U(\chi)(F)$ with $u\cdot X=X+y$.

For $c\in F^\times$ put $t=\chi(c)$, the image under $\chi$ of the base
point `gmBasePoint c`.

- `Langlands.Aubert.General.RepresentedParabolic.cocharacter_point_mem_centralizer`: $t$ lies in the dynamic
  centralizer of $\chi$, because points of $\mathbb G_m$ commute.
  `Dynamic.centralizer_le_parabolic` then puts $t$ in the rational
  parabolic.
- `cocharacter_smul_of_mem`: $t\cdot X=c^2X$ for $X$ of weight two. The
  action of $t$ is the adjoint action of the coefficient point of the
  base point composed with $\chi$ (`AffineWeil.sectionsCoeffEquiv_target`).
  That coefficient point is the constant point
  (`Langlands.Geometry.Building.constantPoint_eq_sectionsCoeffEquiv`). The weight condition at it
  gives the factor
  `characterValue_powerHom_constantPoint_gmBasePoint`, here $c^2$.

Let $u$ be the unipotent point with $u\cdot X=X+c^{-2}y$. Then $ut$
lies in the rational parabolic, by `Dynamic.unipotent_le_parabolic`.
Linearity of the adjoint action gives
$(ut)\cdot X=c^2(X+c^{-2}y)=c^2X+y$.

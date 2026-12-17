# Additivity and pullback of the degree-two Kummer class

`Langlands.Geometry.proEtaleChern` proves `ProEtaleChernStatement` for any
natural number $\ell$. Write the given short exact sequence on the small
pro-étale site of $X$ as
\[
  0\longrightarrow R_X\xrightarrow{i_X} U_X
    \xrightarrow{\pi_{X,0}} G_X\longrightarrow 0,
\]
where $G_X=\mathbf G_{m,X}$, $U_X$ is the limit of units under $\ell$th
powers, and $R_X$ is the limit of the groups of $\ell^n$th roots of unity.
In the derived category of abelian sheaves, let $\delta_X:G_X\to R_X[1]$
be the connecting morphism. For $L\in\operatorname{Pic}(X)$ let
$e_X(L):\mathbf Z_X\to G_X[1]$ be `lineBundleEtaleClass`.
Then `chern` is the composite
\[
  c_X(L) = \delta_X[1]\circ e_X(L),
\]
using the canonical identification $R_X[1][1]\simeq R_X[2]$ in
`kummerComposite`. The identity $e_X(L\otimes M)=e_X(L)+e_X(M)$ is
`tower_lineBundleEtaleClass_mul`. Postcomposition distributes over this
sum, which proves `additive`.

## The comparison of short exact sequences

Let $g:X\to Y$ and put $F=g^*$ on pro-étale abelian sheaves. The map
$u:F G_Y\to G_X$ (`pullGm`) is adjoint to restriction of units along
$V\times_Y X\to V$ for each chart $V$ over $Y$. Restricting a root of
unity and then taking its underlying unit gives the same section as
restricting the underlying unit (`roots_direct`). By adjunction this
proves `kernel_pull` for roots realized as kernels. Transport through
`rootsOfUnitySheafIsoKernel` gives `inc_pull` for the sheafified roots.
Thus, for the canonical comparison $r_n:F\mu_{\ell^n,Y}\to\mu_{\ell^n,X}$
and the inclusions $j_{X,n}, j_{Y,n}$ into units, we have
$u\circ F(j_{Y,n})=j_{X,n}\circ r_n$.

The maps $u\circ F(\pi_{Y,n})$ form a cone over the tower of units on
$X$ since $F$ is additive and the transition is $\ell$ times the identity
(`ProEtaleKummer.step`). Hence there is a map $b:F U_Y\to U_X$
(`pullTower`) with $\pi_{X,n}\circ b=u\circ F(\pi_{Y,n})$. This uses only
the universal property of $U_X$ and requires no preservation of the tower
limit by $F$. The equation at $n=0$ gives the right square.

Write $p_{X,n}$ for `KummerTate.pr` and let $a:F R_Y\to R_X$ be any map
satisfying $p_{X,n}\circ a=r_n\circ F(p_{Y,n})$ for every $n$.
By `ProEtaleKummer.proj` and `KummerTate.pr_inc`,
$\pi_{X,n}\circ i_X=j_{X,n}\circ p_{X,n}$ (`f_π`), and likewise for $Y$.
Consequently
\[
  \pi_{X,n}\circ b\circ F(i_Y)
  = u\circ F(j_{Y,n})\circ F(p_{Y,n})
  = j_{X,n}\circ p_{X,n}\circ a
  = \pi_{X,n}\circ i_X\circ a .
\]
The projections determine a map into $U_X$, giving the left square
(`kernel_square`). Together $(a,b,u)$ give `pullSequence`.

## Pullback of the boundary

Let $d:F\mathbf Z_Y\to\mathbf Z_X$ be `pullInt`. For $L\in\operatorname{Pic}(Y)$,
`integral_cohomology_site_pullback` and
`Scheme.gmCohomologyMap_toCohomologicalPicardGroup` give `line_pull`,
\[
  u[1]\circ F(e_Y(L))=e_X(g^*L)\circ d .
\]
Here $F$ on derived arrows denotes `mapSingleArrow` with its shift and
single-object comparisons. Exactness of $F$ gives a short exact sequence
on applying $F$ to the one on $Y$. By
`FiniteExactArrow.mapSingleArrow_kummerComposite`, $F(c_Y(L))$ is the
boundary composite for this sequence with input $F(e_Y(L))$.

For its connecting morphism $\delta'$, the third square of
`ShortComplex.ShortExact.singleTriangle.map` for `pullSequence` is
$a[1]\circ\delta'=\delta_X\circ u$. The lemma `boundary` shifts this
square once, uses naturality of the identification of the two successive
shifts with shift by two, and composes with the degree-one square. This
proves `naturality`,
\[
  a[2]\circ F(c_Y(L))=c_X(g^*L)\circ d .
\]

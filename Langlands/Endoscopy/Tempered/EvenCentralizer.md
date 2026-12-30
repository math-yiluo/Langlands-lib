# Orientation of an isometry centralizing a standard Levi

`evenCentralizer` proves `EvenCentralizerStatement` for every standard flag $s$.
Let $g$ be a full isometry over the given $p$-adic field $F$ that commutes with
every element of the Levi of `standardParabolic F s`. We show that $g$ has
determinant one, the criterion for membership in `Even.special` given by
`Even.mem_special_iff`.

## Rational elements of the Levi

Choose a square root $r$ of $d$ in an algebraic closure $K$ of $F$. In the
splitting basis $W$ the coordinates form $m+1$ pairs of lines. For each pair,
`LeviTorus.on_axis` constructs a rational special isometry acting in this basis
by $t,t^{-1}$ on the chosen pair and by $1$ elsewhere, with $t\ne\pm1$.
Each such diagonal matrix is block diagonal for the levels of $s$, so
`Geometry.mem_iff` places the corresponding rational point in the Levi.

`Geometry.diag_point` gives the required element with $t=2$ for each
hyperbolic pair and also for the last pair when $d$ is square. If $d$ is
nonsquare, the split torus fixes the final binary plane. For this pair
`LeviTorus.nonsplit` takes
\[
  t=\frac{1+r}{1-r}.
\]
Nonsquareness excludes $r=\pm1$, so both numerator and denominator are
nonzero. The equalities $t=1$ and $t=-1$ would imply $2r=0$ and $2=0$,
respectively, impossible since $d$ is a unit and $F$ has characteristic zero.

Write $D$ for this diagonal matrix. An $F$-automorphism of $K$ fixing $r$
fixes $W$ and $D$. One taking $r$ to $-r$ exchanges the two lines of the
last pair in $W$ and inverts $t$. The swap compensates for the inversion, so
$WDW^{-1}$ is fixed in both cases. `LeviTorus.fixed` descends its entries
by the Galois fixed field criterion and checks invertibility by the nonzero
determinant. `Geometry.point_of_read` then gives the rational special
isometry. This construction also works for $m=0$, when there is only the
binary plane.

## Determinant in the splitting basis

Let $Y=W^{-1}g_K W$. For any $i\ne j$, use the Levi element for the pair
containing $i$. Its diagonal entries $D_{ii}$ and $D_{jj}$ differ because
$1,t,t^{-1}$ are distinct. The $(i,j)$ entry of $YD=DY$ gives
$Y_{ij}D_{jj}=D_{ii}Y_{ij}$, hence $Y_{ij}=0$.

`LeviTorus.form` transports the full isometry equation to $Y^\mathsf{T} JY=J$
for the split Gram matrix $J$. For each pair of opposite indices $(i,i')$,
$J_{i'i}=1$, so the same entry of this equation gives
$Y_{i'i'}Y_{ii}=1$. In `LeviTorus.det_split`, reindexing the diagonal product
by pairs therefore gives $\det Y=1$. Taking determinants in $g_K W=WY$ and
cancelling $\det W$ gives $\det g_K=1$. Injectivity of $F\to K$ gives the
result over $F$.

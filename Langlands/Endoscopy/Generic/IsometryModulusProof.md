# Compatible Cayley charts on the group and the stabilizer

`isometryModulus` proves `IsometryModulusStatement`. Over the local field,
the finite-dimensional spaces have proper norms and any linear injection
has a continuous linear left inverse. This supplies the analytic input of
`isometryChart`, which gives a local volume chart for $G$ using $b$.

Write $X=i(x)$. For $z=\rho(g)$ near the identity, $\sigma(z)bz=b$,
so $\sigma(z)b$ is a unit. Preservation of the additional form $bX$ is
then equivalent to $zX=Xz$. By equivariance and injectivity, this cuts
out the stabilizer of $x$ inside $G$. For $Y=i(y)$ the second skew
condition is

$$\sigma(Y)bX+bXY=b(XY-YX)=0.$$

Since $b$ is invertible, the equation asks that $Y$ commute with $X$.
By hypothesis these $y$ make up the radical of $\omega(x,-,-)$. Applying
`isometryChart` to the two forms gives a volume chart for the stabilizer
from this radical.

Near zero both charts solve the same equation $z(1-Y)=1+Y$, so right
cancellation by $1-Y$ proves compatibility. The same cancellation after
conjugation proves equivariance near zero for each fixed conjugator. The
linear maps used to restrict and conjugate the coordinates are continuous
by finite dimensionality. The two comparisons now give all the chart
hypotheses of `radicalModulus`.

For each $t\in F^\times$, take a conjugator $u$ supplied by the hypothesis
$u\cdot x=t^2 x$. Write $\alpha$ for conjugation by $u$, $S=G_x$ and
$K=\ker(\omega(x,-,-))$. The conclusion of `radicalModulus` says that
$\alpha$ preserves $S$ and gives the ratio

$$
\frac{\operatorname{mod}_S(\alpha|_S)}{\operatorname{mod}_G(\alpha)}
=\chi_F(t)^{\dim_F(V/K)},
$$

where $\chi_F$ is the additive Haar scaling character `distribHaarChar F`.

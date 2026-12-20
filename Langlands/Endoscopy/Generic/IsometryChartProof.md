# The Cayley correspondence for simultaneous isometries

`isometryChart` proves `IsometryChartStatement`. In the ambient algebra,
the equation $z(1-x)=1+x$ is equivalent to $(z+1)x=z-1$. It gives
$(z+1)(1-x)=2$. Since $2$ is a unit, invertibility of either factor
implies invertibility of the other. Thus the maps

$$C(x)=(1+x)(1-x)^{-1},\qquad D(z)=(z+1)^{-1}(z-1)$$

are mutual inverses where $1-x$ and $z+1$, respectively, are units.
For $z=C(x)$, multiply the equation $\sigma(z)b z=b$ on the left by
$\sigma(1-x)$ and on the right by $1-x$. Both factors are units. The
difference between the two sides becomes

$$\sigma(1+x)b(1+x)-\sigma(1-x)b(1-x)=2(\sigma(x)b+bx).$$

Thus the isometry equation holds exactly when $\sigma(x)b+bx=0$. This
works for each $b_j$ in the family without any invertibility assumption
on $b_j$.

Choose an open neighborhood $U$ of the identity where the equations
describe the image of $G$. The source consists of $y$ with $1-i(y)$ a
unit and $C(i(y))\in U$. The target consists of $g$ with $\rho(g)\in U$
and $\rho(g)+1$ a unit. The equivalence puts $C(i(y))$ in the image of
$\rho$ and $D(\rho(g))$ in the image of $i$, so taking preimages produces
mutual inverses. The unit locus is open and inversion is continuous there.
Together with the embedding and the continuous linear left inverse these
facts give the required open partial homeomorphism $e$. Since $C(0)=1$
and $\rho$ is injective, $e(0)=1$. The relation
$\rho(e(y))(1-i(y))=1+i(y)$ holds on the open source, so `cayleyVolume`
establishes the volume assertion.

# Twisting determinant of a chart for an exchange

`ExchangeChartStatement` gives the twisting determinant of a norm chart for an involution admitting a complementary projection. At a chart point $p=i(t)e$ with a regular model it is $2^r$, where $r$ is the dimension of the kernel of $1-d(\operatorname{Int}(p)\alpha)$ on the entire Lie algebra.

Let $G,H$ be affine group schemes over a field $K$ of characteristic zero, with $G$ locally of finite type. Use a [norm chart](../SimultaneousTransfer/GeometricNorm.md) for automorphisms $\alpha$ of $G$ and $\theta$ of $H$. `Exchange.IsProjection` requires $\alpha^2=1$ and an idempotent endomorphism $R$ of $G$ with the following two properties on all test schemes.

* $R(xyx^{-1})=xR(y)x^{-1}$.
* $\alpha(R(x))R(\alpha(x))=\alpha(x)$.

These equations describe the projection $(x,y)\mapsto(x,1)$ for an exchange of factors, without requiring product coordinates on the geometric chart.

## Origin

The [ambient torus](ChartDiscriminant.md) is the centralizer of the neutral fixed group of $A=\operatorname{Int}(p)\alpha$. Equivariance under conjugation lets $R$ preserve this centralizer. The square of $A$ is conjugation by $p\alpha(p)$, a fixed point of $A$. Regularity puts the full fixed subgroup in the torus, so this square acts trivially there. Finally the complementary projection relation makes $2dR-1$ anticommute with $dA$. The [linear determinant calculation](ExchangeTorus.md) then accounts for the power of two. This is a derived calculation of the torus contribution to the change of quotient in the KS fourth factor.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 p. 28 for the ambient torus and §4.5 p. 46 for the fourth factor.

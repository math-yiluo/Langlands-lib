# Local orders at a simple intersection

Consider a root induction with endoscopic root set $S$ contained in the
Levi root set $M$. Let $Z$ be a toral representative of an integral regular
parameter over a nonarchimedean local field $F$. Write $P_A$ for the product
of the root evaluations on a set $A$, $P$ for the full product and $\nu$ for
the additive valuation on the separable closure normalized over $F$.
`ToralPoint.ProductOrders` records the three orders of $P_S,P_M,P_{M^c}$.

Suppose the generator coordinates $v$ represent the parameter, with the
reduced discriminant $\Delta$ constructed from a `TameResultant` as in
`DiagonalResultant`. If $\nu(\Delta(v))\leq 1$,
`RootInduction.productOrders_of_simple` shows that the orders must be one
of the following four triples.

| $\nu(P_S)$ | $\nu(P_M)$ | $\nu(P_{M^c})$ |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 1 | 1 | 0 |
| 0 | 2 | 0 |
| 0 | 0 | 2 |

The generator chart evaluates the endoscopic and ambient discriminants at
$P_S$ and $P$ respectively. Applying the square identity for $\Delta$ and
taking orders gives
$$
2\nu(\Delta(v))=\nu(P)+\nu(P_S).
$$
Both $S$ and $M$ are closed under their own reflections. Applying
`RegularParameter.integralRootOrders` twice yields natural numbers
$a,b,c,d$ with $\nu(P_S)=a$, $\nu(P_M)=b$, $\nu(P_{S^c})=2c$ and
$\nu(P_{M^c})=2d$. Factoring $P$ in the two ways gives
$a+2c=b+2d$, and the bound above gives $2a+2c\leq 2$. The integer
solutions yield exactly the listed possibilities for $(a,b,2d)$.

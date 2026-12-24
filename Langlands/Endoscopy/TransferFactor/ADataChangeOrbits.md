# From one orbit to the change factor

`ADataChange.pairing` assembles the orbit calculation of Langlands and
Shelstad, *On the definition of transfer factors* (1987), Lemmas 3.2.C–D.
Let $R$ be the roots with a gauge, let $y_x$ be an odd equivariant family
of cocharacters and let $b_x=a'_x/a_x$ be even and equivariant. Suppose
a fixed dual point $\kappa$ satisfies
$\kappa(y_x)=1\longleftrightarrow x\in R_H$ on $R$.

`index` assigns a symmetric root its Galois orbit and assigns all asymmetric
roots the same extra index. Each fiber is stable under Galois and negation.
Multiplying the cocycles of the restricted families and regrouping the
finite product by these fibers recovers the original cocycle. The proof of
`changeClass_prod` also tracks local constancy of the cocycle representatives.
The asymmetric fiber has trivial class.

For each symmetric orbit use the representative returned by the quotient's
`out`. The scalar $b_x$ is fixed by the stabilizer of the unordered pair
$\{x,-x\}$. Hence the quadratic restriction of the $\chi$-datum gives
$\chi_x(b_x)=1$ for norms and $-1$ otherwise. `value_piece` combines this
with the pairing on a single orbit. Its value is $1$ inside $R_H$ and
$\chi_x(b_x)$ outside.

Finally the test by $\kappa$ makes $R\setminus R_H$ Galois stable. Its
symmetric orbits are exactly the symmetric orbits of $R$ whose chosen
representatives lie outside $R_H$. Multiplicativity of the pairing gives
`aDataChangeFactor` with precisely these representatives.

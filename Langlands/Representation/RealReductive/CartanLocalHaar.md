# Local exponential coordinates for Cartan Haar measure

Let $G$ be a linear real reductive group with ${}^0G=G$, let $\mathfrak h$
be a θ-stable Cartan subalgebra and let $H$ be its Cartan subgroup.
`fullCartanExp` is $e:\mathfrak h\to H$ induced by the group exponential.
For each Haar measure $\mu$ on $H$, `exists_fullCartanExp_haar` gives an
open neighborhood $U$ of zero on which $e$ is injective, with open image,
and an additive Haar measure $\lambda$ on $\mathfrak h$ such that

$$
\int_H f(y)\,d\mu(y)=\int_U f(e(X))\,d\lambda(X)
$$

for every integrable complex function vanishing outside $e(U)$. Its
pullback is integrable on $U$. This local form of Weyl integration in
Cartan coordinates is used to compare integrals near the identity in
the setting of Wallach, *Real Reductive Groups I* (1988), §7.6.1,
printed pp. 254–255. It follows directly from the exponential chart and
translation invariance.

## Chart

Commutativity in the Cartan algebra implies that $e(X)$ centralizes the
Cartan and that $e(X+Y)=e(X)e(Y)$. Use the faithful linear realization
of $H$ and its exponential Lie algebra characterization from
`CartanWeylSubgroup`. In a sufficiently small ambient ball around zero
the exponential is injective, and every vector exponentiating into $H$
belongs to the Cartan algebra. Take $V$ to be the corresponding Cartan
ball and $U$ the ball of half the radius. The image of $U$ is the
preimage in $H$ of the exponential image of the smaller ambient ball,
hence is open. The closure of $U$ is compact and $U+U\subseteq V$.

## Measure comparison

Fix an additive Haar measure $\nu$. For measurable $B\subseteq U$ with
measurable image, integrate
$1_B(x)1_{e(U)}(e(x)^{-1}y)$ against $d\nu(x)d\mu(y)$. Integrating in
$y$ first gives $\nu(B)\mu(e(U))$. In the other order the inner integral
vanishes outside $e(V)$. For $y=e(w)$ with $w\in V$, injectivity on
$V$ makes the integrand $1_B(x)1_U(w-x)$. The substitution $x\mapsto w-x$
interchanges $B$ and $U$. Tonelli's theorem therefore gives

$$
\nu(B)\mu(e(U))=\nu(U)\mu(e(B)).
$$

Both measures of the chart are positive and finite. For any measurable
$S\subseteq H$ take $B=e^{-1}(S)\cap U$, whose image is $S\cap e(U)$.
The equality gives $e_*(\lambda|_U)=\mu|_{e(U)}$ for
$\lambda=(\mu(e(U))/\nu(U))\nu$. The integral and integrability claims
follow by pushforward and the vanishing assumption.

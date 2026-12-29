# The comparison cocycle and the first component

`descentFirst` proves `DescentFirstStatement` from the geometric and
localization hypotheses in [DescentFirst](DescentFirst.md). The argument
follows C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.6, p. 883 and VII.7.7, pp. 891–894
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
We use $j,m,\alpha$ for the book's $j_{\rm sc},\bar m,\bar\alpha$ and put
$x=\iota(j)m$, with $\iota$ the diagonal map. The torus coordinates
already incorporate transport to the starred torus via the inclusion $e$.

## The diagonal centre

Identify $I$ with its image in $H$ under `D.j` and write
$\partial Y(\sigma)=Y\sigma(Y)^{-1}$. In `central_conjugate` the
rational factor $g$ cancels from the boundary of $\pi(j)\zeta Yg$.
By hypothesis this boundary is central in $I$, and $\partial Y(\sigma)$
differs from $\pi(\alpha(\sigma))$ by an element of $Z(I)$. Passing to
$I/Z(I)$ removes that element as well as $\zeta$ and $\sigma(\zeta)$.
Thus $\pi(j\alpha(\sigma)\sigma(j)^{-1})$ belongs to $Z(I)$. By the
hypothesis on the preimage of $Z(I)$ the element inside $\pi$ is central.

`diagonal_error` extends the inverse of this geometric element diagonally.
Substituting $\iota\alpha(\sigma)=m e(\beta(\sigma))^{-1}\sigma(m)^{-1}$
gives $\sigma(x)e(\beta(\sigma))x^{-1}$. The diagonal centre is central
in the adelic group, so conjugating by $x^{-1}$ leaves the element unchanged.
Consequently
$$
x^{-1}\sigma(x)e(\beta(\sigma))\in\iota Z(G(\bar F)).
$$

## Lifting and projecting

The displayed element is the image under $e$ of a diagonal torus point
$z_\sigma$. In `torus_cocycle` take $\psi(\sigma)=z_\sigma\beta(\sigma)^{-1}$.
Then $e(\psi(\sigma))=x^{-1}\sigma(x)$, and injectivity and equivariance
of $e$ give the cocycle identity. Local constancy follows by injectivity
from `TensorGaloisPoint.conjugate_isLocallyConstant` for the orbit of $x$.
This proves both assertions of (15).

Commutativity of the torus gives the inverse cocycle `invCocycle ψ`.
Applying `mapCocycle` to the coefficient quotient `Adelic.proj T` gives
a locally constant cocycle $b$. Its values agree with the projections of
$\beta(\sigma)$ because $\psi(\sigma)\beta(\sigma)=z_\sigma$ is diagonal.
The last comparison on p. 894 cites (14). The central product needed
here is the second assertion of (15) on p. 893.

## Local representatives and the class in $Q_1$

Let $a$ be the given adelic class. At each place, `Place.Represents`
supplies a representative $c_v$ of its restriction and a torus correction
$\xi_v$. Identifying the local torus with its image, `local_comparison`
conjugates the central boundary $c_v(\sigma)=\partial(x_v\xi_v)(\sigma)$
by $x_v^{-1}$. Compatibility of evaluation with localization identifies
$x_v^{-1}\sigma(x_v)$ with $\psi_v(\sigma)$. Hence
$$
c_v(\sigma)=\xi_v\sigma(\xi_v)^{-1}\psi_v(\sigma)^{-1},\qquad
\psi_v(\sigma)^{-1}=\xi_v^{-1}c_v(\sigma)\sigma(\xi_v).
$$
The second identity is the change of representative in `compare_class`.
The restrictions of $a$ and $[\psi^{-1}]$ therefore coincide. Joint
injectivity of localization, assumed in the statement, gives equality
of the adelic classes. Projecting yields $\operatorname{project}(a)=[b]$
in $Q_1$, the equality $u_1=q_1$.

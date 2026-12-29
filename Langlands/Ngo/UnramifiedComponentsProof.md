# Computing the neutral integral subgroup by reduction

`Langlands.Ngo.unramifiedComponents` proves `UnramifiedComponentsStatement`.
The component group of the special fibre appears in the cokernel
calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.9.7, p. 53, and in the exact sequence preceding (8.2.8)
in Proposition 8.2.7, p. 147. The result here gives the integral coset
criterion used to pass from components to representatives.

## The kernel in a chosen presentation

First work over a local domain $R$ with fraction field $K$. Suppose
$\varphi\colon M\to N$ induces the identity on the common generic group
and presents the relative identity component. Let $e\colon N\simeq W$
identify the target with a smooth affine group scheme. Write $r$ for
reduction of sections of $W$ followed by projection to the rational
component quotient of its special fibre. Write $f$ for generic evaluation
in $N$ after applying $e^{-1}$.

By `RelativeIdentityComponent.comp_open`, the composite $e\circ\varphi$
still presents the relative identity component. By `reductionComponent_ker`,
$r(x)=1$ exactly when $x=e(\varphi(y))$ for some $y\in M(R)$.
For such a section, `integralPointMap_identity` identifies $f(x)$ with
the generic value of $y$. Conversely, suppose $f(x)$ is the generic
value of a section $y$ of $M$. Then $\varphi(y)$ and $e^{-1}(x)$
have the same generic value in $N$. By `integralPointMap_injective`
they are equal, giving the required factorization of $x$.

## The coset criterion

Now take $R$ to be the integers of the algebraic unramified extension
and write $M_R,N_R$ for the base changes of the given models. Geometric
connectedness of the fibres of $M$ ensures that the relative identity
component description persists under this base change. Write $U_M$ for the
image of $M_R(R)$ under generic evaluation. Since both $r$ and $f$ are
homomorphisms, applying the kernel calculation to $xy^{-1}$ gives

$$
r(x)=r(y)\quad\Longleftrightarrow\quad
f(x)f(y)^{-1}\in U_M.
$$

For an integral value $b$ of $N_R$, take a section giving that value
and transport it through $e$ to a section $x$ of $W$. Then $f(x)=b$.
Surjectivity of $r\circ s$ provides $i$ with $r(x)=r(s(i))$, so
$b f(s(i))^{-1}$ belongs to the neutral integral subgroup. This uses
only the given surjectivity and makes no uniqueness assumption on $i$.

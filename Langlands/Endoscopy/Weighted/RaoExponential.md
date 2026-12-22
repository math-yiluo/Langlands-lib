# Exponential coordinates on positive weight spaces

Arthur, *The local behaviour of weighted orbital integrals*, §5, p. 246,
uses Lie algebra coordinates for the unipotent contribution to the local
shift calculation of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195. `RaoExponentialStatement` is
a derived statement about those coordinates. It treats both the space
of weights at least two in the [orbit domain](RaoDomain.md) and the full
positive space needed for the unipotent radical.

Let $G$ be a smooth affine group over a characteristic-zero nonarchimedean
local field $F$. For a rational cocharacter $\chi$, let $W_1$ be the sum
of the strictly positive weight spaces in the rational Lie algebra and
$U$ the dynamic unipotent radical. Fix an injective linear map
$i:F^\alpha\to\operatorname{Lie}(G)(F)$ into $W_1$ with $\alpha$ finite.
The statement gives a closed embedding $E:F^\alpha\to G(F)$ with values
in $U(F)$. Its range equals $U(F)$ if $i$ has image $W_1$. In the
[series graph](LocalExponential.md), $g$ is an exponential of $i(x)$
exactly when $g=E(x)$. Moreover $E(0)=1$, $E(-x)=E(x)^{-1}$, and
$$
 \operatorname{Ad}(q^{-1})i(x)=i(y)\quad\Longrightarrow\quad
 E(y)=q^{-1}E(x)q
$$
for every $q\in G(F)$. This formulation allows a subspace that is only
preserved by some elements of $G(F)$.

In each matrix representation $\rho$ of dimension $n$, both $d\rho(i(x))$
and $\rho(E(x))-1$ have zero $n$th power and the entries of $\rho(E(x))$
are polynomials in $x$. The reason for working with positive weights is
that the differential strictly raises representation weights. Thus the
matrix exponential terminates, independently of the residue prime. The
finite matrix logarithm in a faithful representation explains the closed
embedding condition. The full positive space is the Lie algebra of $U$ by
the [dynamic weight description](../../GroupScheme/Dynamic/LieStatement.md),
so that the [unipotent coordinates](../../GroupScheme/Unipotent/ExponentialCoordinates.md)
apply there. This file states the result without a proof.

# The integral twist model at a hyperspecial point

`hyperspecialTwistModel` proves
[`HyperspecialTwistModelStatement`](HyperspecialTwistModel.md). It constructs
an [`IntegralTwistModel`](SurvivingTwists.md) with the given surjection
$q : I \to C$ as its component map. Write $j$ for the inclusion of the
neutral fixed group $D$ on geometric points, $N$ for its image, $\tau$
for the action of $\alpha$ on points and $I=Z(G(F^{\rm sep}))^\tau N$.
Write $K$ for the unramified integral subgroup of the given model of $G$.

## The two integral subgroups

[`primeToFixed`](PrimeToFixedProof.md) gives the closed immersion of $D$
and its connected reductivity. The closed immersion makes $j$ injective.
[`integralFixed`](IntegralFixedProof.md) supplies a reductive integral
model of $D$ with a compatible closed immersion into the model of $G$.
By the [geometric fixed-coset theorem](GeometricFixedCosetProof.md) the
unramified integral subgroup of this model is $j^{-1}(K)$. The extension
of $\alpha$ to the given model preserves integral points after unramified
base change by `IntegralModel.Hom.unramifiedIntegralPoints_map_le`.
The proof of `preserves` transports this inclusion into the geometric
points by `baseChangeCoeffEquiv_map` and `affinePointsTarget_naturality`.

The [unramified Lang theorem](UnramifiedUnitLangProof.md) supplies one Galois
element $s$ for both models. Its restriction to $K$ is the automorphism
$\varphi$ with inverse given by $s^{-1}$. Naturality of coefficient
extension makes $j$ and $\tau$ Galois equivariant. Thus the Galois group
preserves $N$ and the fixed center, hence also $I$. Since $N$ is the image
of $\ker q$ under the inclusion of $I$, each map $a\mapsto q(t(a))$ for
$t$ in the Galois group factors through $q$. In `descend`, surjectivity
of $q$ shows that the maps induced on $C$ by $s$ and $s^{-1}$ are inverse.
This gives the required automorphism $\sigma$ of $C$ and the same
equivariance on restriction to $I\cap K$.

## The two Lang equations

Given $c\in C$, take $a\in I$ above it. The
[central lift theorem](TwistCentralLiftsProof.md) gives a fixed central point
$z$ with $z^{-1}a\in N$ and $z^r=1$ for some positive $r$ prime to the
residue characteristic. Thus $q(z)=c$. By
[integrality of central torsion](UnramifiedCentralTorsionProof.md), $z\in K$.
Choose a positive orbit period $n$ of $z$ under $s$.

For $f(x)=s(x)z$, put $P_i=f^i(1)$. The proof of `periodic_center`
uses three inductions. Centrality lets us take the $r$th power of
$s(P_i)z$ factor by factor, giving $P_i^r=1$. Also $s^n(P_i)=P_i$
since $s^n$ fixes $z$, and $f^i(x)=s^i(x)P_i$. Consequently

$$
 P_{n(d+1)}=f^n(P_{nd})=P_{nd}P_n,\qquad P_{nr}=P_n^r=1.
$$

This is `PeriodicDefect s z` with the reversed product convention. The
Lang criterion on $K$ gives $y\in K$ with $s(y)^{-1}y=z$, as required
for the lift in [`IntegralComponentData`](IntegralTwistClasses.md).

For its kernel condition, take $a\in I\cap K$ with $q(a)=1$ and a
solution of $s(y)^{-1}y=a$ in $K$. Write $a=j(d)$, so $d\in j^{-1}(K)$.
The Lang criterion on $K$ gives a positive period for the reversed
product of $a$. The map $j$ intertwines $x\mapsto s(x)d$ with
$x\mapsto s(x)a$ and hence intertwines their iterates. Injectivity
pulls the period back to $d$. Applying the Lang criterion on $j^{-1}(K)$
gives a solution there. Its image solves the equation in $N\cap K$.

## Galois defects and support

Every Galois conjugate of $k\in K$ is some $s^i(k)$ with $i\geq 0$.
Thus an $s$-fixed point of $K$ is Galois fixed. If $d_i=s^i(k)^{-1}k$,
then $d_0=1$ and $d_{i+1}=s(d_i)d_1$. Stability of $I$ gives membership
of all defects in $I$ as soon as $d_1\in I$.

The left coordinate of $x^{-1}\xi x$ at $\xi$ is $x^{-1}\tau(x)$ by
the adjoint action hypothesis. This coordinate belongs to $K$ for
$x=k^{-1}$ with $k\in K$. Conversely, if $a\xi a^{-1}\in K\xi$, the
geometric fixed-coset theorem applied to $x=a^{-1}$ gives
$a^{-1}=j(d)k$ with $k\in K$. Inverting gives $a=k^{-1}j(d)^{-1}\in KN$.

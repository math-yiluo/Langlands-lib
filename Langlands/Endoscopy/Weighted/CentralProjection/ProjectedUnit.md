# The two projected unit tests in twisted descent

`ProjectedUnitStatement` combines the rank and strict positivity calculation
of [DescentValuation](DescentValuation.md) with the integral model criterion
of [HyperspecialTest](HyperspecialTest.md). It concerns the two arguments of
Waldspurger §6.3, p. 172, before any comparison of orbital measures.

## Geometric character test

Let $T$ be a commutative group scheme over $E$ and $x$ a point of its Lie
kernel. For $T$ the geometric centralizing torus of the initial regular
semisimple element, `torusEval x` is the character evaluation in §4.1.
It is defined on actual characters by
$$
\chi(x)=1+\varepsilon\,\texttt{torusEval}(x)(\chi)
\quad\text{in }E[\varepsilon]/(\varepsilon^2).
$$
Reduction at $\varepsilon=0$ gives the constant term one. Multiplication
of units then proves additivity in the character. Lean also states that
this evaluation commutes with the differential of every morphism of
commutative group schemes. The valuation hypothesis is imposed directly
on the infinitesimal coefficients of $x$ for all geometric characters.

## Projection and the integral models

Use the hypotheses and notation $M,G,H,\rho$, `eM`, `eG`, `eH`, $g,z,d$
of [DescentValuation](DescentValuation.md). Identify the character lattice
of $M$ with that of $T$ by `eT`, and write
$$
m=\texttt{torusEval}(x)\circ\texttt{eT},\qquad h=d\circ\texttt{eH}.
$$
Assume the two compatibility equations in the chain of §5.3 and the
single bound $\operatorname{rank}Y+1<p$ on the original lattice with its
faithful finite action. Here $p$ is the prime residue characteristic of
$E$. If $x$ passes the geometric test, `RetainsUnit` holds for both $m$
and $h$. These are the two families of projections in the use of §5.7
on p. 172.

Specifically take any induced based datum $D$ and identify its character
lattice with the relevant one by `e`. The geometric decomposition by
`centralPull D` gives a central evaluation $a$ and a covering evaluation
$d'$. Both are positive. For each pair of affine integral models and a
morphism of the cover to the ambient group, use the two valuation rings,
spanning cotangent generators and `CoverCoordinates` of
[HyperspecialTest](HyperspecialTest.md). Let $z'$ be a rational central
vector with `CenterCoordinates` given by $a$. Write $J$ for the actual
differential of the morphism, $L$ for the ambient model lattice and $L'$
for the covering lattice. Then
$$
z'\in L,\qquad L'=J^{-1}L,\qquad
\forall y,\quad z'+Jy\in L\ \Longleftrightarrow\ y\in L'.
$$
The last test includes every conjugate that occurs on the covering side.
The identification `e` should be chosen compatibly on the center when
the geometric centralizing torus and the integral model torus differ.
The matching equations, integral models and their coordinate data are
inputs. The positivity of the two projected components and the integral
unit tests are conclusions. There is no hypothesis of integrality on the
central vector, nor a new rank bound for an induced group.

This is a derived result for the restricted unit comparison. See
J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§§4.1, 4.4, 5.2–3, 5.7 and 6.3, pp. 141, 145, 150–151, 157–158, 160 and 172.

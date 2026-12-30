# Rational representatives of Levi cosets

Let $G$ be a connected reductive group over a field $k$ and let
$m:L\to G$ exhibit a rational Levi of a rational parabolic. Let
$e:U\to\operatorname{Spec} k$ be an effective epimorphism of schemes.
Suppose $g\in G(U)$ has the following property for every pair of maps
$a,b:T\to U$ over $k$.
$$
 g(a)^{-1}g(b)\in m(L(T)).
$$
`LeviCosetDescentStatement` asserts that there are $r\in G(k)$ and
$z\in L(U)$ with $g=e^*r\cdot m(z)$. Thus the coset $gL$ has a rational
representative. No quotient scheme for $G/L$ is required in the hypothesis.

This is derived from `parabolicDynamic`, `dynamicFlagQuotientExistence`
and the rational Levi retraction. In the comparison of ordinary orbits in
Arthur, *A stable trace formula I. General expansions*, §1, pp. 16–22,
(1.6)–(1.7), a geometric conjugator gives such a coset when its ambiguity
lies in a Levi. The descent assertion itself works over arbitrary fields.

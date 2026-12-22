# Semisimplicity in a twisted Levi at an ambient strongly regular point

`LeviSemisimpleDescentStatement` is a geometric input to the use of
constant terms on a Levi. Let \(F\) be a nonarchimedean local field of
characteristic zero. Take affine group schemes \(G,M\) locally of finite
type over \(F\), with automorphisms \(\alpha,\beta\) and
[Levi coordinates](LeviCoordinates.md). These coordinates include the
reductivity, rational Levi, finite geometric outer order and twisting
conditions. Write \(j\) for the map of twisted spaces on rational points.

Suppose \(y\in M(F)\) and \(j(y)\) admits a
[strongly regular model](Source.md) in \(G\). The assertion is that
\(\operatorname{Int}(y)\beta\) preserves a Borel pair of \(M\) over an
algebraic closure of \(F\). This is precisely `TwistedSemisimple β y`.
The assumption on \(j(y)\) includes semisimplicity, commutativity of
the full centralizer and the torus condition on its neutral component.

The statement isolates the semisimplicity part of passing from an
ambient strongly regular point to a common regular row. The definitions
follow Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.1.3, p. 5. The application is the orbital description of
constant terms in I.3.1, pp. 56–57, and the use of smaller Levis in
I.4.2, pp. 76–78. This file states the implication without proving it.

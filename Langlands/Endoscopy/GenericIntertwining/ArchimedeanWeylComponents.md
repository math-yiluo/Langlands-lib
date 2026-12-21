# The Weyl integral on both components

This module compares the absolutely convergent operator of AGIKMS
(arXiv:2410.13504v3, §1.7 and Appendix A.6) with its two-component lift.
Write $i:H\to G$ for the open inclusion. For source and target radicals
$M,N$ in $G$ and representative $a$, `IntegralAt` asserts that the kernel
$n\mapsto F(g n^{-1} a)$ descends to $(aMa^{-1}\cap N)\backslash N$,
is Bochner integrable there, and has the specified integral. This is the
formula in the convention $F(g)=f(g^{-1})$.

`onRadical` identifies a subgroup of $H$ with its image in $G$ as a
topological group. `onDomain` applies this isomorphism on representatives
of a left quotient. Its hypothesis identifies membership in the moved
source radicals, so it identifies the equivalence relations, even for a
nonnormal intersection. `domainInc` checks this for $a=i(w)$ by injectivity.
For $a=i(w)\epsilon$, `domainOuter` uses conjugation by $\epsilon$ to
replace the source parabolic by its reflected parabolic in $H$.

Assume the connected operator realizes the absolutely convergent integral
and satisfies the image condition in `ArchimedeanDiagonal`. For each of the
two quotient homeomorphisms, use the pushforward of the connected measure.
Composition with the inverse transports both integrability and the integral.
Writing $g=\epsilon^b i(x)$ identifies the kernel with the connected kernel
at $x$ on restriction $b$. In the reflected case one first uses the section
$g\mapsto F(g\epsilon)$. The two formulas are `integral_lift` and
`integral_liftOuter`. Each integrates over just one quotient, with no factor
from the index of the subgroup. Neither proof requires analytic connectedness
of $H$.

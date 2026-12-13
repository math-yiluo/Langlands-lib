# Two inputs for the compact Cartan derivative estimate

`CompactCartanTestEstimateReductionStatement` states that the two assertions
below imply `CompactCartanTestEstimateStatement`. All three propositions
use the same groups with connected real points, elliptic Cartan subalgebras,
positive systems and compatible measures on the zero group, Cartan subgroup
and left quotient. Write \(F_f\) for `invariantIntegral` on the ρ-cover,
\(V=\mathfrak h\cap{}^0\mathfrak g\), and \(p_s\) for the real Schwartz
seminorm with empty derivative words and nonnegative exponent \(s\).
The tests are compactly supported members of `schwartzSubmodule d`.

## Integral estimate

`CompactCartanTestL1Statement` uses any additive Haar measure on \(V\).
There are a neighborhood \(U\) of zero, a nonnegative constant \(C\),
a natural number \(q\) and a nonnegative real \(s\) such that
\[
 \varepsilon^q\int_K |F_f(x\widetilde{\exp} Y)|\,dY\le C p_s(f)
\]
for every test, every center \(x\) on the cover, \(0<\varepsilon\le1\)
and every compact \(K\subset U\) where all positive root characters
at the translated exponentials are at distance at least \(\varepsilon\)
from 1. This is a bound on a real set integral. The smoothness in the
next assertion gives integrability on these compact sets.

The model is Wallach, *Real Reductive Groups I* (1988), §§7.4.3–5,
printed pp. 244–247. There the cutoff is on the squared modulus of the
Weyl denominator. On the compact Cartan all root characters have unit
modulus, so the individual cutoffs give a lower bound
\(\varepsilon^{2|P|}\) on that square. Enlarging the loss to an integer
power is harmless. A small exponential chart identifies the two Haar
measures up to scale, and translation preserves Haar measure. The
half-sum coordinate has unit modulus on both sheets. Passing from the
group integral to a compatible quotient integral costs the fixed mass
of the compact Cartan. These comparisons motivate the stated variant.

## Radial derivatives

`CompactCartanTestRadialStatement` asserts smoothness on the regular
open set and gives a single order bound \(b\). For each real word \(w\)
and exponent \(s\ge0\) there are finitely many words \(u_j\) of length
at most \(b\) and a constant times a finite sum of mixed Schwartz
seminorms \(A\). For every test \(f\) there are tests \(g_j\) with
\(p_s(g_j)\le A(f)\) and
\[
 \partial_w F_f=\sum_j\partial_{u_j}F_{g_j}
\]
throughout the regular set. This formulation requires no choice of
linear maps from \(f\) to \(g_j\).

Wallach §§7.4.4–6, printed pp. 245–247, give smoothness and the central
operator identity with integral ρ. The finite module argument of §7.A.4.2,
printed pp. 278–280, expresses any Cartan operator in terms of finitely
many generators over the radial image of the center. Expanding these
generators in real words gives the residual order bound. The central
operators on the test and scalar coefficients can be absorbed in the
new tests, whose order-zero seminorms are controlled by mixed seminorms.
Here the half-sum exponential is supplied locally by the ρ-cover, with
no integrality assumption on the original subgroup.

## Analytic implication

The implication isolates the estimate in §7.A.4.2 from the group theory.
One route is to average derivatives over directions pointing into a
regular chamber. At scale \(t\) the integral estimate and change of
variables cost a fixed power of \(t^{-1}\). Integration by parts against
a smooth density in the directions costs at most another \(b\) powers
after the radial reduction. Taylor expansion to higher order can then
recover a uniform pointwise estimate at the initial regular point. No
extension through a root wall occurs in these statements.

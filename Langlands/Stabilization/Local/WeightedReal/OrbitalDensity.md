# From an orbital density to a continuous form

`OrbitalDensityStatement` isolates the measure argument for continuity in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3, printed p. 474. It uses the test spaces of V.1.2, pp. 468–469.
Arthur, *The local behaviour of weighted orbital integrals* (1988), pp. 255–256,
defines the induced union of orbits $\gamma^G$ just before (6.6). His
Corollary 6.2 gives absolute continuity on that union, which for singular
$\gamma$ may differ from the orbit through $\gamma$. The proof also uses
absolute convergence. Both the local finiteness needed below and the choice
of orbit space matter when using this argument.

Let $X$ be a Hausdorff second countable smooth real manifold without boundary
of finite dimension, with its Borel measurable space. Take a measure space
$(Q,\mu)$, a measurable map $p:Q\to X$ and a complex density $w$ integrable
over the inverse image of **every compact** $K\subseteq X$. This last
hypothesis concerns compact sets in the ambient manifold even if $p$ is not
proper. The measure and density include all quotient measures, characters,
weights and discriminant factors in an orbital application.

The statement asserts that
\[
  J(f)=\int_Q w(q) f(p(q))\,d\mu(q)
\]
converges absolutely on the whole smooth compact test space and defines a
continuous complex linear form for `testTopology E X`. For a test with
closed support in a compact $K$ and $|f|\le B$ on $K$, the bound is
\[
 |J(f)|\le \left(\int_{p^{-1}K}|w|\,d\mu\right) B.
\]
In particular, chart seminorms of order zero suffice.

Take another manifold $A$ with the same topological and smooth hypotheses
and a smooth height map $H:X\to A$ such that $H\circ p=a$ almost everywhere.
There exists a compact height test equal to one in a neighborhood of $a$.
The same absolutely convergent integral gives a continuous complex linear
extension $L$ for `almostCompactTopology E V H`, with
\[
  J((b\circ H)f)=b(a)L(f)
\]
for every smooth compact height test $b$ and every almost compact $f$.
This gives independence even for cutoffs equal to one just at $a$. The
single-height condition is appropriate for an individual orbital integral.
This analytic statement does not establish the measure description or its
hypotheses for a particular group.

The statement is derived by bounding the integral over the support and
using the continuity of a fixed cutoff coordinate in the product topology.
The sources are `moeglin-waldspurger-2016-twisted-stabilization-1`
(SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`)
and `arthur-1988-local-behaviour-weighted-orbital-integrals`
(SHA-256 `f8e6bb69531616bbb36b6170397a638ca5b9d0ee7eae42dc6bcc15412765e589`),
at the printed pages indicated above.

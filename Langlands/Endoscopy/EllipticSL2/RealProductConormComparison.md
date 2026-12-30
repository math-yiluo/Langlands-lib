# Comparing independent orbital decompositions at conorms

`ConormExpansion` records two identities for a pair of global functions
$f,g$ and a choice of orbital data $U,R$. At every positive twisted
central translate $l$, the orbital integral of the translated $f$ is the
source expansion on the formal sum $P(l)$ with coefficients $b,p$.
The stable orbital integral of $g$ shifted by $m.n(l)$ is the torus
expansion on $Q(l)$ with coefficients $b',c$. The same coefficients work
at every translate. This condition permits independent regular vectors
$b,b'$ and imposes no equations between $p$ and $c$.

## A sufficient test for a fixed pair

`torusConorms_iff_conormExpansion` expresses `TorusConorms` by requiring,
for every link and every choice of orbital data, one such expansion with

* equal pushforwards of $b,b'$ by `traceRow`,
* `CalibratedOrbits` for $p,c$, including the signs and individual Jordan
  measure scales after summing the target masses over each fibre of $π$.

There is no regularity restriction on the linked points. The equivalence
uses the group Haar hypotheses of the source formula. The forward proof
takes $b'=b$. For the converse, `sourceExpansion_eq_of_traceRow` applies
`groupRows_sum_eq` from `RealProductSourceExpansion` and leaves every
singular term unchanged. Hence one can take $b'$ on both sides. The
criteria of `RealProductTorusConorm` now apply, including the one that
uses agreement at the identity, transport and a finite exponent character.

## Necessity for a family

Let $F(x),E(x)$ be pairs of fixed global functions with sums $Y(x,l)$
and $Z(x,l)$ satisfying `RegularAgreement` at each translate. Suppose
there is at least one selected real place, the global radicand and the
selected real radicands are nonsquares, the finite sampling region is
open, the central tuples are distinct, and both real group and torus
measures are Haar. Assume that all $Y(x,l)$ together span the complex
space of formal finite combinations of pure source products.

`ConormExpansion.compatible_of_matching` treats a single link with a
single set of coefficients valid over the entire family. If each pair
matches at every translate, `torusExpansion_of_regularAgreement` rewrites
the target value on $Z(x,l)$ as a transferred expression on $Y(x,l)$.
The resulting two linear maps agree on a spanning set. Evaluating them
on single products gives `sourceExpansion_eq_transferred_iff`, hence both
coefficient equations.

`matchesTranslates_iff_coefficients` assumes existence of a common
expansion over $x,l$ at each link and choice of orbital data. Matching
for every $x$ at all translates is then equivalent to the two equations
for **every** such expansion. Sufficiency uses one expansion per link
and the fixed pair criterion. This result assumes the actual orbital
identities and spanning hypothesis. It does not infer necessity for
an arbitrary isolated pair of functions.

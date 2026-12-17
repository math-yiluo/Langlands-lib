# Stable Picard counts in positive extension degrees

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, the formula after
Proposition 8.1.13 and Corollary 8.1.14 (pp. 140–141) concern a product.
For the trivial character the two factors are the number of rational
points of the neutral Picard component and the groupoid cardinality of the
quotient. The use of large degrees in §8.6.8 also enters §8.8.7.

Let a commutative group $P$ act on $M$, with compatible automorphisms
$\sigma$ of $P$ and $\tau$ of $M$. The lemma `picardPow_smul` verifies
compatibility of their powers by induction. `PicardPowers` specifies a
homomorphism $q:P\to C$ and finiteness of the fixed kernel and twisted
groupoid in every positive degree. The geometric application takes $q$ to
be a component projection and the automorphisms to be geometric Frobenius.
For $n>0$, `PicardPowers.mass` is
$$
\#\{g\in\ker q:\sigma^n g=g\}\cdot
   \#\operatorname{TwistedGroupoid}(\sigma^n,\tau^n).
$$
The second cardinality is `stableCard`, including inverse automorphism
orders. The groupoid uses the action on pairs $(m,p)$ with
$p\cdot\tau^n(m)=m$. `mass_one` identifies this product with the original
fixed kernel size times the original twisted groupoid cardinality, using
both power identities and proof irrelevance.

`HasTraces` requires one finite family of finite-dimensional automorphisms
$F_i$ and coefficients $c_i$ over a field $K$ with an embedding into
$\mathbb C$. The mass in **every** positive degree must equal the image of
$\sum_i c_i\operatorname{tr}(F_i^n)$. This allows cohomological signs.
The construction of a trace formula from geometry is a separate hypothesis.

`mass_eq_of_tail` compares two such products with the same embedding.
Their trace families may differ. If the products agree from degree $N$
onwards, injectivity gives equality of the power trace sums starting at
$N+1$. The theorem `Langlands.LinearAlgebra.powerTraceEquality` gives
equality of those sums at every exponent. Mapping back and applying the
trace identities proves equality of the products in every positive degree,
including degree one. No degree-zero groupoid finiteness is required.

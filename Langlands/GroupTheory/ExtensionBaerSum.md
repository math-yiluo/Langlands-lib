# Baer sum of central group extensions

Gan and Gao form the fundamental extension for the local covering L-group as
the Baer sum of two extensions of \(F^\times/F^{\times n}\) by the center of the
dual group. They use the same operation over
\(\mathbb{A}_k^\times/(k^\times\mathbb{A}_k^{\times n})\) for the global
construction. See Gan–Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §5.2, printed p. 213
(PDF p. 231), and §13.2, printed p. 244 (PDF p. 262). The registered source
`gan-gao-2018-langlands-weissman-program` has SHA-256
`fabbe056bdec2a5d57a22a0d3ad275640d0343c3f71092a7df427f7ebaebe892`.

`Langlands.GroupTheory.BaerSum` implements this operation for two abstract
Mathlib `GroupExtension`s with common kernel \(A\) and base \(B\). For
projections \(p_1,p_2\), the input to `baerSumQuotient` is
`Pullback p₁ p₂`, the subgroup of pairs with \(p_1(e_1)=p_2(e_2)\).
The subgroup `baerSumRelation` consists of the pairs
\((i_1(a),i_2(a)^{-1})\). Its defining map takes the inverse in the
center of the second group, where inversion is a homomorphism.
The relation is central in the fiber product by centrality in each
coordinate, so it is normal.

The classes of \((i_1(a),1)\) and \((1,i_2(a))\) agree because their
quotient is the anti-diagonal pair indexed by \(a\). The theorem
`baerSum_agree` gives this equality as an equality of homomorphisms
from \(A\). The common value \(p_1(e_1)=p_2(e_2)\) descends to
`baerSumProjection` since it sends the relation to \(1\).
The theorems `baerSumProjection_quotient` and
`baerSumProjection_quotient_snd` compute the projection on a pair
using either coordinate.

In `baerSumExtension`, injectivity follows because an anti-diagonal pair
with second coordinate \(1\) has parameter \(1\), by injectivity of
\(i_2\). Every pair over \(1\) is \((i_1(a),i_2(b))\) by exactness of
the input extensions. Its class is the image of \(ab\) by agreement of
the kernel maps, which proves exactness in the middle. For a given
element of \(B\), choosing a lift in each factor gives a pair over
that element and proves surjectivity. Theorem `baerSumExtension_central`
uses centrality of \((i_1(a),1)\) in the pullback and the fact that a
surjective homomorphism carries central elements to central elements.

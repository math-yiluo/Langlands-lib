# Compact approximation in the mixed Schwartz seminorms

`Langlands.RealReductive.schwartzCompactApproximation` proves
[SchwartzCompactApproximationStatement](SchwartzCompactApproximationStatement.md).
Given a Schwartz function on `⁰G`, the proof constructs a single sequence
of compactly supported Schwartz functions. For each pair of derivative
words and each real exponent, it bounds the corresponding seminorm of
the error by a finite constant times `1 / (1 + n)`. The argument retains
the connectedness hypothesis of the statement but does not use it.

## A cutoff on the ambient algebra

Write `A` for the finite-dimensional real algebra and identify group
elements with their images in its units. The map
\(p(g)=(g,g^{-1})\) from `⁰G` to \(A\times A\) is a closed embedding.
Indeed, `⁰G` is closed in the group, the group embeds as a closed
subgroup of the units, and `Units.isClosedEmbedding_embedProduct`
embeds the units by their value and inverse. We identify the opposite
algebra in the second coordinate with its underlying topological space.

By `isCompact_cartanLength_sublevel`, the part of `⁰G` where
\(\sigma(g)\le n\) is compact. If \(B_n\) bounds \(\|p(g)\|\) there,
`exists_scale` takes \(a_n=(|B_n|+1)^{-1}\), so \(p_n=a_np\) maps that
set into the open unit ball. Fix a smooth bump \(b\) equal to one on the
closed unit ball and zero outside the closed ball of radius two. Put
\[
 F=1-b,\qquad e_n=(F\circ p_n)f,\qquad g_n=f-e_n.
\]
Since multiplication by \(a_n\ne 0\) is a homeomorphism, the preimage
under \(p_n\) of the closed ball of radius two is compact. It contains
the support of \(g_n\).

## Mixed derivatives and the tail bound

`Profile` describes smooth complex functions on the ambient product which
vanish on the open unit ball and are constant outside the closed ball of
radius two. Each is bounded by compactness of the latter ball. For any
such function \(H\), the left and right invariant derivatives of
\(H\circ p_n\) in direction \(X\) are again of this form. In fact,
`left_factor` and `right_factor` replace \(H\) by \(dH(V)\), with the
respective vector fields
\[
 V_L(u,v)=(uX,-Xv),\qquad V_R(u,v)=(Xu,-vX).
\]
These follow by differentiating the images of \(g\exp(tX)\) and
\(\exp(tX)g\). Both fields are independent of \(n\). The new function
vanishes wherever the old one is locally constant, so its bound is also
independent of \(n\).

For the empty words, `decay_base` bounds the weighted supremum of
\((H\circ p_n)k\). The product vanishes for \(\sigma\le n\). On the
complement `weight_shift` uses
\[
 \Xi^{-1}(1+\sigma)^s\le (1+n)^{-1}\Xi^{-1}(1+\sigma)^{s+1}.
\]
Thus a bound for \(H\) times the order-zero seminorm of \(k\) at
\(s+1\) supplies the constant. Monotonicity in the exponent allows the
use of \(\max(s+1,0)\) to establish finiteness for every real \(s\).

`decay_left` and `decay_mixed` induct by removing the last letter of a
word, which acts first in the corresponding composition. The product
rule either changes the ambient function as above or differentiates
\(k\). For a left word, bounds on all left derivatives at \(s+1\)
suffice. For a right word, appending one letter to the right word in
each defining seminorm shows that a right derivative of a Schwartz
function is Schwartz. The triangle inequality adds the two constants
at each step. This proves the claimed bound for \(e_n\) in
\(\mathbb R_{\ge 0}\cup\{\infty\}\). Its finiteness and smoothness of
\(e_n\) give Schwartz membership, hence also that of \(g_n\) by
subtraction. The bound tends to zero for each fixed seminorm.

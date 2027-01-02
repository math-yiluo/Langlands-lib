# Comparing rational images by simultaneous descent

Use the notation of `LieLocalization`. The common fixed ring in \(B\)
for the Galois action on the first factor is \(1\otimes A\), by
`TwistedElliptic.exists_adele_of_fixed`. The joint Galois conjugators over
\(K\) extend along the left inclusion. Applying `jointDescent` to any
transporter from \(X\) to \(Y\) therefore gives a point \(y\in G(A)\).
The equality of the two orbit map fibres gives the transporter criterion
for every conjugator. Injectivity of extension from \(A\) gives uniqueness.
Commuting the tensor factors puts the group conjugacy in the order used
by `fromAdeles` and `fromClosure`.

The rational analogue of `jointDescent` uses the fixed field theorem
for \(K/k\). Thus for \(h\in G(K)\), the vector \(\operatorname{Ad}(h)X\)
comes from a rational \(Z\) exactly when \(hth^{-1}\) comes from a rational
section \(s\). For any \(u\in G(A)\), take the product of the extensions of
\(u\) and \(h\), in that order. On the Lie side the product carries \(X\)
to \(Y\) exactly when \(u\) carries \(Z\) to \(Y\). On the group side it
carries \(t\) to \(y\) exactly when \(u\) carries \(s\) to \(y\). Both
equivalences use naturality and injectivity of extension from \(A\).

Starting with a rational Lie lift, use \(s\) as the representative of
the rational group class. In the other direction, choose a representative
of a class in the preimage under `localize` and extract \(h\) and \(u\)
from the geometric and adelic conjugacies. The two product tests give
the desired lift in each case.

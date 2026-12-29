# The isomorphism given by a continuous section

`sectionTwist` proves `SectionTwistStatement`. This is the topological
group calculation underlying Kaletha, *Covers of reductive groups and
functoriality*, arXiv:2209.14357v2, (3.1.4), p. 47, with the transition
of (2.6.2), p. 33.

In product coordinates, joint continuity of the action implies continuity
of multiplication and inversion in the semidirect product. In these
coordinates the kernel inclusion is the slice at the identity, closed
because the base is T₁, and projection is open. The equivariant embedding
of the centre then gives `ordinary`, the split dual extension. The theorem
`CoveredLGroup.law` supplies the laws for its twists.

Write $i$ for the inclusion into the target extension, $r$ for projection
and $p$ for the given section. To multiply two values of
$(a,w)\mapsto i(a)p(w)$, move $i(b)$ across $p(w)$ by conjugation, replace
$p(w)p(v)$ by its factor times $p(wv)$, and commute that central factor
past the kernel elements. This gives precisely the twisted product.
Exactness gives the first coordinate of the inverse at $y$ as the unique
preimage of $y p(r(y))^{-1}$ under $i$. It is continuous because $i$ is
an embedding. The second coordinate is $r(y)$. Both inverse identities
follow by cancellation and the section equation. The displayed formula
determines the equivalence pointwise.

Normalization of the factor at the identity gives $p(1)=1$, so the map
fixes the prescribed kernel. Its values on the distinguished lifts and
its projection follow directly. For a new section $p'$ with
$p(w)=i(j(c(w)))p'(w)$, the transition of `CoveredLGroup.law` multiplies
on the left by the same central correction. Commuting this correction
with $i(a)$ proves compatibility. The coordinate formula determines the
transition uniquely.

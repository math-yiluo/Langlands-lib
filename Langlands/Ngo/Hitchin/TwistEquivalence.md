# Translation on the Hitchin fibre

The Picard action of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(2010), §4.3, and the product construction in §4.15, p. 84, involve
comparison of pairs twisted by different torsors. This module derives the
corresponding bijection on arrows from the unit and associativity maps of
`PicardActionCoherence`.

Fix an invariant characteristic map, a parameter, affine group schemes
$G$ and $J$ with $J$ commutative, and a stabilizer evaluation. For a
$J_a$-torsor $R$, `HiggsFiber.twistBy` is translation by $R$. Given a
section of a contracted product, `cancelTwists` constructs a natural
isomorphism from the identity to the two successive translations by
inserting the section and applying associativity. Naturality follows
from the corresponding laws for these two operations.

Suppose $J$ is also flat and locally of finite presentation. The difference
map trivializes the product of $R^{-1}$ and $R$, and the symmetry map
transports its section to the reverse product. Applying `cancelTwists` in
both orders yields `twistEquivalence`, with inverse translation by $R^{-1}$.

For $D$ a contracted product of $L^{-1}$ and $R$, `twistHomEquiv` gives
$$
  \operatorname{Hom}(R\cdot P,L\cdot Q) \simeq \operatorname{Hom}(D\cdot P,Q).
$$
It applies the fully faithful inverse of translation by $L$, then uses
associativity at the source and cancellation at the target. This comparison
is in the global Hitchin fibre and does not require an open trivialization.

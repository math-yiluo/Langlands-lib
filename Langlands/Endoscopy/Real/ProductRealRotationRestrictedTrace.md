# Original and reflected points on two restricted sections

The construction combines `restrictedSection_matches` and
`restrictedSection_oriented` with `Frame.ratio_eq_signedClassSum_of_move`.
It expresses `SignBlock.ratioSum` using the two sections obtained by
factoring the ambient parameter in chamber order.

Fix an ambient chamber $C$, a move $a$ and a map $p$ selecting the planes
of one block. Its inherited parity $d_p$ is `flipProduct (-1) (a.2 ∘ p)`.
The equality `flips_restrictedMove` follows by reindexing the product.
`blockReflection` is the identity for `false` and inverts the distinguished
coordinate `chamberOrder hn none` for `true`. Its flip product is therefore
$+1$ or $-1$, respectively.

For a nonempty block, `Frame.restrictedTrace` evaluates the signed sum over
oriented classes of `restrictedSection` at the corresponding Cartan
preimage. The sign is the smaller compact Cartan numerator sign.
`SignBlock.IsRestrictedTrace` requires the block model and the class sum to
use the same smaller degree, discriminant character, and order isomorphism.
The smaller input includes connected real points, a compact Cartan with
preconnected subgroup, positive system, independent frame forms, a Haar
measure on the norm-one subgroup `R.zeroGroup`, discrete data, and a chamber
with ordered weights $C.\mathrm{weight}\circ p$. The discriminant on $j$
is $(-1)^{m+1}$ in degree $2(m+1)$. The matching orthogonal section and
its orientation follow from the restriction calculation. In the empty
case the model is `emptyBlock`, and the two values are $1,0$.

With nonzero block denominator, `IsRestrictedTrace.eq_ratio` gives the
parity quotient with parity $d_p$ at the original point and $-d_p$ at the
reflected point. For the empty block this follows by evaluating the empty
determinants. `eq_classTrace` compares these values with any `IsClassTrace`
for the same ordered weights. `exists_restrictedTrace_iff` shows that the
existence of such a class trace suffices to realize the new model and trace,
by keeping the smaller data and using the degree and discriminant forced
by the given match. Conversely, the restricted section provides such a
match. This equivalence concerns existence and does not identify arbitrarily
chosen sections.

For complementary positive and negative sign blocks, `flipProduct_blocks`
gives $d_+d_-=\mathrm{flips}(a)$. Thus the two terms of `jointTrace`
use the two allowed parity pairs $(d_+,d_-)$ and $(-d_+,-d_-)$. In
`jointTrace_eq_ratioSum` the case $d_+=-1$ interchanges the two summands.
Both block denominators must be nonzero. The result is a comparison of
Cartan values and does not assert a normalization of endoscopic transfer.

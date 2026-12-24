# Products in the canonical Tits section

`canonicalTitsProduct` proves `CanonicalTitsProductStatement` for a split
pinning over a field. This is the reduced-word construction in Langlands
and Shelstad, *On the definition of transfer factors* (1987), §2.1, and the
sign formula of Lemma 2.1.A. The proof uses the pinned lifts in the
normalizer throughout.

## Reduced expressions

Write $s_a$ for the reflection at a simple root $a$ and $n_a$ for its pinned
lift. In `Langlands.Group.RootBase` the length counts positive roots made
negative. The results `exists_list_length_eq`, `len_le_length` and
`minimal_iff` show that shortest words exist and have exactly this length.

The exponents in `titsBraid` are orders in the relative Weyl group. They
agree with the orders of $s_a s_b$ in the Weyl group of the root datum
because both groups act faithfully on the character lattice and the two
products have the same action there. Thus `prod_map_eq_of_braid`
(Matsumoto's theorem) applies to the pinned lifts. Choose one shortest word
for each $w$ and define $n(w)$ by multiplying its lifts. Every shortest word
for $w$ gives the same product. Induction on such a word also identifies the
character action of $n(w)$ with the weight action of $w$.

## A single step

If $wa$ is positive, appending $a$ to a shortest word for $w$ increases the
length by one, giving $n(w)n_a=n(ws_a)$. If $wa$ is negative, the same
argument at $ws_a$ gives $n(w)=n(ws_a)n_a$. The rank-one calculation
identifies $n_a$ with the element $w(1)$ of the linked root parametrization,
using the opposite factor pair. Then `RankOneRelation.Data.w_one_mul_self`
gives $n_a^2=a^\vee(-1)$ in the torus, as in the square calculation in
`TitsNormalizerExactnessProof`. Moving this torus factor past $n(ws_a)$ by
`conj_map_inclusion` and `Splitting.corootValue_map` gives

$$
n(w)n_a = (ws_a a)^\vee(-1)\,n(ws_a).
$$

In the second case $ws_a a=-wa$ is positive. This describes the factor in
both cases by testing the sign of $ws_a a$.

## Accumulating the signs

For fixed $u$ put

$$
D(u,v)=\{i>0 : u^{-1}i<0,\ (uv)^{-1}i>0\}.
$$

Here inequalities denote root signs. Suppose $va>0$ and put $w=uv$.
Compare $D(u,v)$ and $D(u,vs_a)$ root by root. A positive root that a simple
reflection sends to a negative root must be its own simple root. Consequently
an index could drop out only if $w^{-1}i=a$, which would give $u^{-1}i=va>0$.
Conversely a new index must satisfy $(ws_a)^{-1}i=a$, so it is $j=ws_a a$.
For this index $w^{-1}j=-a$ and $u^{-1}j=-va$, so it enters exactly when it
is positive. In `defect_step` the products over the two sets are compared
pointwise for arbitrary factors in a commutative monoid.

Induct on a shortest word for $v$ by removing its last letter. The empty
word has no signs and gives $n(1)=1$. The length bound and the change of
length by one show that the shorter word is minimal and the last step
increases length. Applying the single-step calculation at the product of
$u$ and the shorter word gives exactly the extra factor described by
`defect_step` with $i\mapsto i^\vee(-1)$. The inclusion of the torus is
multiplicative, giving the claimed product before $n(uv)$.

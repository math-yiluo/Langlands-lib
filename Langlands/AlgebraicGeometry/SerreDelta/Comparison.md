# Comparing normalization defects by finite flat ranks

`SerreDelta.specialization_of_bound` treats a morphism $Y\to A$ with
a finite relative divisor $J$ satisfying `AdmitsBound`. For two
field-valued points $a,b$ whose images are related by specialization
from $a$ to $b$, it compares finite simultaneous normalizations $\xi,\eta$
of the respective fibres. The bound supplies numerator ideals $I,H$
for $\xi,\eta$ with the same denominator pulled back from $Y$.

Use [`valuation_bridge`](Closure.md) to write $a$ as the generic point
of a map from $\operatorname{Spec}V$ and to obtain a field $F$ mapping
compatibly to $\operatorname{Spec}V$ and the field point $b$. The
lemma `change_square` exhibits the direct fibre over $F$ as a pullback
of each family. Functoriality of ideal pullback identifies the two
denominators there.

In `compare_bridge`, extend $I$ to a flat numerator $D$ over $V$ by
[`extend_numerator`](Closure.md). Both $V(D)$ and the denominator
subscheme are finite flat over the integral affine base
$\operatorname{Spec}V$. Their ranks are constant by
`nativeFiniteFlatRankComparison` and are preserved under pullback by
`Scheme.Hom.finrank_of_isPullback`. With $d$ denoting the rank of the
closed subscheme of an ideal over its field, this gives

$$
d(I)=d(D_F),\qquad d(J_a)=d(J_b).
$$

The lemma `special_le` compares $D_F$ with $H_F$. The pullback of $\eta$
is still bounded and its source is smooth over $F$, hence regular,
normal and locally Noetherian. By [`maximal`](Degree.md) we have
$D_F\subseteq H_F$. The resulting closed immersion
$V(H_F)\hookrightarrow V(D_F)$ induces a surjection on the coordinate
algebras of these finite schemes. Thus $d(H)=d(H_F)\le d(D_F)=d(I)$.

Finally [`degree_identity`](Degree.md) gives
$\delta(\xi)+d(I)=d(J_a)$ and $\delta(\eta)+d(H)=d(J_b)$.
The preceding rank comparisons yield $\delta(\xi)\le\delta(\eta)$.

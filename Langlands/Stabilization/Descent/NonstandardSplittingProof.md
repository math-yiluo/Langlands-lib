# Counting the kernels in the nonstandard splitting diagram

`nonstandardSplitting` proves [`NonstandardSplittingStatement`](NonstandardSplitting.md).
The calculation follows Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.9.4 (2)–(3), printed pp. 926–928, with the
normalization of VI.4.2, printed p. 678, and the coroot scales of
VII.9.1, printed p. 923,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

Let $J$ and $J_v$ be the fixed dual centre maps from side 2 to side 1
with common multiplier $n$, and $q_2,q_1$ the two vertical maps.
Write $k_i=|\ker q_i|$. The commuting square says
$(\prod_{v\in U}J_v)q_2=q_1J$. Here both lower products are indexed by
$U$, as in (3) and the horizontal arrow on p. 928, despite the printed
$V$ in the two lower corners. Before normalization, the product
of local kernel orders counts the kernel of the lower horizontal arrow.

For a surjection $f$, restriction to $\ker(gf)$ surjects onto $\ker g$
with kernel equivalent to $\ker f$. `compositeKernel` applies the group
order formula to this restriction. `productKernel` identifies the kernel
of a product map with the product of the kernels. `kernelSquare` therefore
gives

$$
k_2\prod_{v\in U}|\ker J_v|=|\ker J|k_1.
$$

The surjectivity and finite kernels of the horizontal arrows come from
[`DualCenterData.kernel`](../../Endoscopy/Nonstandard/DualCenterKernelProof.md).
To lift a tuple through $q_1$, lift each component
through $J_v$, lift the resulting tuple through $q_2$ and then apply $J$.
The positive left hand side of the count forces $k_1>0$, hence finiteness
since `Nat.card` is zero on infinite types.

For the rank comparison, `squareIsogeny` sets every scale to one and
the multiplier to two. Neither the fixed centre nor its rank depends on
the scales. The resulting map is squaring with kernel
of order $2^a$ for rank $a$, by the same fixed centre theorem. Squaring
commutes with $q_2$, so the count with both vertical maps equal to $q_2$
gives $k_2\prod_v 2^{a_v}=2^a k_2$. Cancelling $k_2$ and comparing
exponents yields $a=\sum_v a_v$. This derives the rank equality from
the hypotheses on $q_2$ alone, including when $U$ is empty.

Multiplying the original count by $n^{-a}=\prod_v n^{-a_v}$ gives
$k_2\prod_v c_v=c k_1$. Casting to the reals, clearing the positive
denominators and multiplying by the common real factor $d$ gives
$(d/k_1)\prod_v c_v=c(d/k_2)$. This step never divides by $d$.
The proof concerns the diagram in fixed centre coordinates. Its
application to the tuple of Levis requires the geometric identifications
described in the statement.

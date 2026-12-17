# Comparing the two orders of the GL weight spaces

`Langlands.Endoscopy.TwistedGL.orderedWeyl` proves `OrderedWeylStatement`
for every block shape $B$ and every `Strings B`. The lemmas in `Strings`
apply to individual weights, blocks and coordinates.

The weight spaces come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§3.3, pp. 66–69. The orders and direction of $w_2$ are on p. 68, and
the description of $w_1$ as the internal long element opens §3.4 on p. 69.
The proof concerns the finite permutations and dimensions used there.
It makes no claim about regularity or nonvanishing of intertwining operators.

## Opposite weights

For a summand of degree $d$, a zero-based position $k$ contributes its
summand's dimension at doubled exponent $a=d-1-2k$. Replacing $k$ by
$d-1-k$ changes $a$ to $-a$ (`weight_rev`). This bijection fixes the summand
index, so `Finset.sum_equiv` identifies the two sums of dimensions
(`width_neg`). This counts all occurrences separately, even for repeated
summands, and also works when a weight is absent.

The reflection sends every element of the support to another element of
the support (`neg_mem_support`). In a fixed outer block let $L$ be the
list `levels` of distinct doubled exponents. It is strictly decreasing
because it reverses the increasing enumeration (`levels_strictAnti`).
Thus $-L$ is strictly increasing, takes values in the support and has length
equal to its cardinality. By `Finset.orderEmbOfFin_unique` it is the
increasing enumeration. Reading that enumeration in reverse gives
$L(\operatorname{rev} j)=-L(j)$ (`levels_rev`).

## Comparing slots

`first_lt_iff` writes each slot as an outer block and an index in its
list of levels. `BlockShape.flattenBlockEquiv_lt_iff` compares these pairs
lexicographically. Within one block `exponent_flattenBlockEquiv` and strict
decrease convert increasing indices into decreasing doubled exponents.

For the second order, write $s$ for `secondOrder` and $a_i$ for `exponent i`.
By `Tuple.eq_sort_iff'` the pair $(-a_{s(i)},s(i))$ is strictly increasing
in lexicographic order. Strict monotonicity on the linear order of slots
also reflects strict comparison, giving an equivalence. When the exponents
agree, the first comparison reduces $s(i)<s(j)$ to strict increase of the
outer block. This proves `second_lt_iff`. In particular, if $i<j$ and
$s(j)<s(i)$, a tie would imply $s(i)<s(j)$, so $a_{s(i)}>a_{s(j)}$
(`exponent_gt_of_secondOrder_inversion`).

## Coordinate permutations

`label_reversal` computes reversal on a first-order slot. It fixes the outer
block and reverses the level index. By `levels_rev` and `width_neg` it negates
the doubled exponent and preserves the size. The first comparison now gives
`reversal_lt_iff`. Distinct outer blocks keep their order, while within one
block negation reverses every strict comparison.

Applying size preservation at each inverse image proves
`permutedShape_reversal` by extensionality. With the target shape thus
identified, `CuspidalSupport.blockIndex_blockPermutation` shows that the
first-order block of $w_1 x$ is the reversal of the block of $x$
(`blockIndex_w₁`). By `ProductLeviMinimalIndex.blockIndex_eq_flatten`,
the original block is the outer label of this refined block. It stays
fixed, proving $w_1\in\mathrm{blockWeyl}(B)$.

Finally `blockPermutation` reads old blocks in the order of the new slots.
The permutation for $s$ therefore carries first coordinates to second
coordinates. Its inverse $w_2$ is `second.blockPermutation secondOrder⁻¹`
by `blockPermutation_permute_symm`. Since `permutedShape` takes the forward
map of blocks, `permutedShape_reverse` gives `permutedShape second secondOrder = first`.

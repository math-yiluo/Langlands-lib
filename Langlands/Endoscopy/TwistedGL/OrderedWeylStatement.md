# The two orders used in the GL quotient

`Langlands.Endoscopy.TwistedGL.OrderedWeylStatement` states the finite
combinatorics of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
 §3.3, pp. 66–69, and the description of the internal
long element at the start of §3.4, p. 69. It is a consequence of the
weight-space construction, for arbitrary numerical `Strings B`. This file
states the result without proving it.

Write $a=2\alpha$ for the integer weight and $i$ for the original Levi
block. Within each block the total dimensions at $a$ and $-a$ are equal.
Indeed, reflection of the position in each string exchanges the two fibres
without changing the dimension contributed by a position.

The first block list orders the pairs $(i,a)$ by increasing $i$ and then
decreasing $a$. The second orders them by decreasing $a$ and then increasing
$i$. Both comparisons in the statement are equivalences. The second uses
`secondOrder` to read the labels of a second-list block in the first list.
In particular, a tie in the exponent keeps the order of the outer blocks.

Reversal within each outer block negates the exponent and preserves the
size. It reverses exactly those pairs from a common outer block. Thus it
acts as the internal long element. Its coordinate permutation $w_1$ belongs
to the Weyl group of the outer Levi and its action on block sizes fixes the
first list.

The coordinate permutation $w_2$ from the second list to the first is
`second.blockPermutation secondOrder⁻¹`. The inverse in this expression
arises because `blockPermutation` takes the map from new slots to old slots.
The corresponding forward permutation of blocks `secondOrder` takes the
second shape to the first in `permutedShape`. Every pair it inverts has
strictly decreasing exponents in the source. This is the order inequality
used for the second-to-first map in Lemma 3.3.1. The statement concerns
permutations and makes no assertion about regularity of operators.

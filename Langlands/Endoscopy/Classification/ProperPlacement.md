# Placing pairs in the ordered split

The ordered factors of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6 depend on the actual choice of signs. The component group in §1.10 identifies some choices. This module derives a way to realize a class in a residual image while keeping the original signs fixed.

For a presentation $p$ write $D$ for `p.added`, the multiset of its GL blocks together with their conjugate duals. Write $t$ for the restriction of $s$ to the retained places. `p.Together s δ` means that every inserted good occurrence has bit $δ$, and if $δ\ne 0$ every GL block is good. Thus the whole of $D$ belongs to the positive side for $δ=0$ and to the negative side otherwise. In the notation of `Together.plus` and `Together.minus`, the two untwisted multisets are

$$
(P^+(s),P^-(s))=
\begin{cases}
(P_0^+(t)+D,P_0^-(t)) & δ=0,\\
(P_0^+(t),P_0^-(t)+D) & δ\ne 0.
\end{cases}
$$

The negative formula reindexes the filtered sum by the placement equivalence, counting both copies. The positive formula follows by cancellation from the total multiset. In `Together.lift` all flip coordinates in the pair word vanish, so padding $t$ recovers the class of $s$. In the zero case `Together.pad_eq` gives literal equality by evaluating at retained and inserted places.

## One GL block

`Padded.together` shows that if $p$ removes one pair and $s$ has a padded class, a permutation of equal block occurrences puts the pair together. `movePlaces` changes the placement equivalence only. A block outside the good family already works on the positive side. For a good block with different bits on its two copies, some retained occurrence has the same block. Indeed, otherwise `freshBlocks_of_one` gives a detector that vanishes on padded classes and reads the sum of the two bits, contradicting their inequality. A retained bit agrees with one of the two. Exchange that retained occurrence with the other copy.

Consequently, under `PairRemoval`, `Presents`, non-temperedness and injectivity of conjugate duality, `exists_together` characterizes failure of `SimpleSides` by the existence of a single-pair presentation with `Together`. This follows from `SimpleSides.iff_no_single` and the two implications above. The result determines the parameter multisets before twisting. It makes no assertion about transfer of test functions.

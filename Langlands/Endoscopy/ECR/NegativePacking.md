# Packing negative Jacquet factors into segments

Theorem `NegativePacking.pack` gives the order inequalities and the injection (♮) in the proof of Proposition C.5.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, pp. 177–178. It is a conditional combinatorial step. Its inputs are the initial embedding, the endpoint convention $k_{n+1}=0$ and the three local properties in `Rules`.

Fix the residual representation. A pair $(a,b)$ stands for $\Delta([-(x+b),-(x+a)]_\rho)$. The list `word k (n+1)` records the consecutive blocks of $k_i$ singleton factors for $0\le i\le n$. In `E A t` the initial factors have the form $(0,z)$ with endpoints in the multiset $A$. Their segments are nested. Their order is immaterial by the unlinked commutation used on p. 178. The list $t$ retains the order of all later factors.

* `absorb` puts a leading $(0,z)$ from the list into the multiset.
* `exchange` is the local consequence of commutation and the two-segment exact sequence invoked on p. 178. On an irreducible subrepresentation the transposition either gives an embedding in the reversed induction or kills the subrepresentation. The kernel branch joins $(0,i)$ with $(i+1,i+1)$.
* `maximal` excludes an exposed leading singleton at $-(x+i+1)$ by maximality of $x$.

`slide` inducts on the multiset of preceding segments. In the transposition branch it recurses with the crossed segment saved at the front of the remaining list. Once another segment absorbs the singleton, the saved segment can return to the multiset. Exhausting the multiset contradicts `maximal`. Thus each singleton must extend one segment of endpoint $i$.

`packRow` repeats this argument for $s$ copies against $r$ available segments. The newly extended segments have endpoint $i+1$, so each step decreases the supply by exactly one. This proves $s\le r$ and leaves $r-s$ unextended segments. `partialPacking` inducts on the last index, keeping an arbitrary suffix and exactly $k_i$ segments at endpoint $i$. At the last index the convention on $k_{n+1}$ gives the multiset `negativeSegments id n k` and an empty suffix. The comparison of standard modules and the realization of the local rules on actual induced representations are separate from this argument.

# Removing the endpoint blocks

`initialSegments` proves [InitialSegmentsStatement](InitialSegments.md), the multiset calculation in AGIKMS, Lemma 7.2.2(2), pp. 122–123. The standard module uses only positive heights. The parameter formula includes height zero as well.

By `mem_initialEven`, a selected Weil class $b$ occurs at length one with positive even multiplicity, hence at least twice. Its nonempty finite set of lengths contains its maximum. Under the oddness hypothesis this maximum is $2y+1$ for $y$ equal to `initialY φ b`, as `initialY_top` shows.

For any subset $A$ of the selected classes, `initialRest_add` proves that adding the removed pairs back to the remainder recovers $\phi$. To see that subtraction is exact, count a block $(b,d)$ in the sum of the removed pairs. Its count is zero outside $A$. For $b\in A$ only the term indexed by $b$ contributes, and its count is

$$\mathbf{1}_{d=1}+\mathbf{1}_{d=2y+1}.$$

When both indicators equal one, the lower bound of two applies. When $y>0$, we remove just one copy at length one. Thus removing only the positive-height pairs preserves length-one support (`mem_initialRest_one`). This last argument needs no oddness assumption.

For `initialTwists_eq`, split the selected classes into those of positive height and those of height zero. Exact subtraction and cancellation show that the positive-height remainder is the full remainder plus the removed pairs of height zero. Marking each such pair with twist zero gives exactly the two shifted blocks of length $y+1=1$ and doubled twists $\pm y=0$. Additivity of the multiset map finishes the equality, including when either sum is empty.

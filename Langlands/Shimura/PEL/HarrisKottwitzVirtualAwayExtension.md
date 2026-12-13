# Extending the away component to all places

For the prime-to-$p$ comparison in Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1, pp. 439–440, one needs a single adelic change of basis. `VirtualAway.awayRestriction` forgets the real and $p$-adic coordinates of a rational adele. The supporting lemmas transfer a conjugacy principle for all places to the retained places.

Let $A$ be a finite-dimensional rational algebra, $a$ a unit in $A$, and $x$ a unit of the tensor product of the prime-to-$p$ finite adeles with $A$. `exists_adelic_extension` gives a unit of the full adelic tensor algebra restricting to $x$ and equal to $a$ at every omitted place. Extend a scalar by zero, checking the restricted-product condition via the exceptional finite set. Tensor induction then extends $x-1\otimes a$ by zero. Add the diagonal image of $a$ and perform the same construction for the inverses. The two products equal one by checking basis coordinates at every place.

`isConj_of_adelic` assumes that local conjugacy to $a$ everywhere implies conjugacy by a full adelic algebra unit. If $x$ is locally conjugate to $a$ at every retained place, the extension meets that hypothesis because its other components equal $a$. Restricting the resulting conjugacy gives conjugacy over the prime-to-$p$ finite adeles.

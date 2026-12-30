# Reflection in an orthogonal orbit

In the signed restricted root calculation used for Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, one must follow a root line under the first power of a pinned automorphism that fixes its index. The following height argument is an auxiliary root datum construction for this purpose.

Let the diagram automorphism be $C$, let $i$ be a root, and take a `Descent` for $i$ as in `DiagramCycleDescent`. Write $B$ for the indicated orbit of orthogonal simple roots. For any subset $s$ of $B$, `reflect` acts on the character lattice by

$$
x\longmapsto x-\sum_{a\in s}\langle x,a^\vee\rangle a.
$$

A coroot in $B$ pairs with the result by the negative of its original value if its index belongs to $s$, and by the original value otherwise. This proves involutivity. Inserting a new index composes the formula with the corresponding simple reflection, which shows that roots map to roots.

For the whole orbit, reindexing the sum proves equivariance on roots. Consequently a fixed root goes to a fixed root. If the image were of the form $a+C(a)$ for a root $a$, applying the involution to the two summands would exhibit the same property for the original root.

For $i$ positive and nonsimple, `positive_height` proves positivity at every partial product. Before inserting a new simple root $a$, the intermediate root cannot be $a$, since applying the partial product again would give $i=a$. Thus simple reflection preserves positivity. Height decreases by exactly $\sum_{a\in s}\langle i,a^\vee\rangle$. In `lower` this gives strict decrease for the whole orbit since it contains the pivot and all these pairings are positive.

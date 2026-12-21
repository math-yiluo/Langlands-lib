# Two exact sequences on a symmetric root orbit

Take the [geometric coordinates](RootOrbitUnits.md) for a symmetric
root of Mœglin–Waldspurger I.2.2, pp. 31–33. Let $P$ be the group
of units indexed by the embeddings of the root field. Write $\tau$
for the involution interchanging opposite embeddings, $A$ for its
fixed subgroup and $T$ for the subgroup on which it acts by inversion.

`normSequence` and `quotientSequence` give the two
[geometric sequences](TorusPullback.md)

$$
 1\to T\to P\xrightarrow{x\mapsto x\tau(x)} A\to1,\qquad
 1\to A\to P\xrightarrow{x\mapsto x/\tau(x)} T\to1.
$$

For both maps `positivePart` gives a section by keeping each positive
coordinate and replacing its opposite by one. The proof checks the
product and the quotient on each pair separately. `TorusSequence.pi`
combines such sequences over any family.

Let $x\in P$ be fixed by $\sigma$ and let $a\in A$ be the quotient
of $x$ by the chosen section of its image in $T$. At a positive
embedding $i$ the defect of the norm section on $a$ is one if
$\sigma^{-1}i$ is positive, and $(\sigma a)_i^{-1}$ otherwise.
In the second case $a$ agrees with $x$ at the negative embedding
$\sigma^{-1}i$. Thus `lifted_defect` gives $x_i^{-1}$ there.

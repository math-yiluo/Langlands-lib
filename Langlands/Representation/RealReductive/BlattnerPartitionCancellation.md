# Cancellation of roots in multiset partition counts

Let $P$ be a finite subset of an abelian group with an additive map $p$ to
$\mathbb R$ that is strictly positive on $P$. Let $B_P(x)$ count multisets
of elements of $P$ with sum $x$. This is the multiset convention used by
`blattnerPartitions`. For $C\subseteq P$, `partition_cancellation` proves

$$\sum_{S\subseteq C}(-1)^{|S|}B_P\left(x-\sum_{a\in S}a\right)=B_{P\setminus C}(x).$$

This cancellation is the combinatorial step for removing compact roots from
a partition count for all positive roots. It works in any additive abelian
group under the stated positivity assumption.

`finite_partitions` embeds the partitions in a finite product of finite sets.
Indeed, the multiplicity of each $a\in P$ is bounded above by $p(x)/p(a)$,
as follows by induction on the multiset, and its multiplicities on $P$
determine the multiset. The argument includes the empty set of parts.

`partitionSplit` separates the partitions avoiding a fixed $a\in P$ from
those containing it. Deleting one copy in the second case gives a partition
of $x-a$, and adjoining it again is the inverse. Taking cardinalities gives
$B_P(x)-B_P(x-a)=B_{P\setminus\{a\}}(x)$. Induct on $C$, grouping subsets
according to whether they contain the newly inserted element, and apply this
one-element identity to the two sums after induction.

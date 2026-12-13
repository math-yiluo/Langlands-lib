# Extending a character from compact representatives

This is a general lemma for imposing a character on scalar powers while
requiring triviality on an automorphic subgroup. The argument combines
`exists_complex_character_of_ker_le` with the small subgroup argument of
`KPContinuousStarCharacter` and a compactness argument for choosing the
neighborhood. All hypotheses are stated in terms of abelian groups.

Let $A$ be a commutative group with a topology, $G$ a commutative topological
group, $C$ a closed subgroup of $G$, and $j:A\to G$ and
$\chi:A\to\mathbb C^\times$ continuous homomorphisms. Suppose that
$j^{-1}(C)\subseteq\ker\chi$ and a compact subset $K$ of $A$ supplies
representatives for $j(A)$ modulo $C$. Assume every identity neighborhood
$U$ in $G$ contains a subgroup $L$ such that $j(V)L$ is a neighborhood of
one for every identity neighborhood $V$ in $A$.

Then `exists_continuous_character_of_compact_representatives` gives a
continuous character $\eta:G\to\mathbb C^\times$ trivial on $C$ with
$\eta\circ j=\chi$.

## Finding relations that can be added

`characterRelationNeighborhood` is the complement of

$$ j(\{a\in K:|\chi(a)-1|\ge 1/2\}) C. $$

The excluded set is closed as a compact set times a closed set, and the
kernel condition excludes the identity from it. Take $L$ inside the resulting
neighborhood. If $j(a)\in CL$, take $b\in K$ representing the same coset
modulo $C$. We have $\chi(b)=\chi(a)$ and $j(b)C$ meets $L$, so
$|\chi(a)-1|<1/2$. Apply this to all powers of $a$. The complex estimate
`complex_eq_one_of_forall_norm_pow_sub_one_le` gives $\chi(a)=1$.

## Extension and continuity

Extend algebraically along $A\to G/(CL)$ and pull back to $G$. On $j(V)L$
the extension takes values in $\chi(V)$. The hypothesis on $L$ and the
continuity of $\chi$ give continuity at one and hence everywhere.

`exists_small_subgroup_of_local_lifts` gives a sufficient criterion using a
homomorphism $p$ out of $G$. Suppose arbitrarily small subgroups $L$ contain
a neighborhood of one relative to $\ker p$. Suppose also that for any $V$
as above and all sufficiently small $g$, some $a\in V$ has $p(j(a))=p(g)$.
Shrink the neighborhoods of $a$ and $g$ so that $j(a)^{-1}g$ is small enough
in the kernel to lie in $L$. This supplies $g\in j(V)L$ as required.

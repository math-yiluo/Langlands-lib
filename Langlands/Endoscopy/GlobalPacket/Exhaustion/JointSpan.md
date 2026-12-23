# Exact spanning from a finite joint trace table

`JointSpanStatement` is an internal lemma for comparing the packet expansions of Arthur (Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46) and Mok (Theorem 2.5.2 and (2.5.1)–(2.5.8), pp. 34–35) with a test space that permits joint dependence on all infinite places.

Let $E$ be a complex vector space. For each $i$ take a complex module $A_i$ with continuous addition, negation and multiplication by fixed scalars, a linear map $t_i:A_i\to E$, a continuous linear map $r_i:A_i\to\mathbb C^J$ for a finite set $J$, and a set $W_i\subset A_i$. Write $B_i$ for the closure of the linear span of $W_i$. Suppose the union of the $t_i(B_i)$ spans $E$ algebraically. Then the union of the sets
$$
t_i\bigl(W_i\cup(B_i\cap\ker r_i)\bigr)
$$
also spans $E$ algebraically.

The intended index $i$ fixes the finite test, level and a bound on compact types. The set $W_i$ consists of separated tests at infinity, and $r_i$ is the trace table on all tuples of infinite packet occurrences. These interpretations impose no further hypotheses on the abstract lemma. Density in a particular test space and continuity of its trace table require separate proofs.

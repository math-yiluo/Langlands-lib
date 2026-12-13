# Two-step recursion for simple root balls

The recursion isolates the counting argument behind Casselman, *The unramified principal series of p-adic groups I. The spherical function* (1980), §1, p. 390, (10), (12)–(15), and the even and odd terms in §3, p. 399. Here the sets increase from an integral subgroup of measure one.

Let $C$ be a continuous group automorphism, $K$ a compact open subgroup and $N$ an open subgroup with $C(K)\subseteq N\subseteq K$. Put

$$B_0=K,\qquad B_1=C^{-1}(N),\qquad B_{m+2}=C^{-1}(B_m).$$

The two inclusions prove monotonicity. Eventual entry into $K$ under iteration of $C$ gives exhaustion. In `assemble`, the height of $x$ is the least $m$ with $x\in B_m$. The lemma `on_shell` proves a predicate at that least index from the first three shells and the implication from $Cx$ to $x$ with index increased by two. The third shell needs its own argument because $Cx$ then belongs to $K\setminus N$.

Suppose $[K:N]=rb$ and the inverse automorphism scales Haar measure by $r^2b$. The index formula gives $rb\,\mu(N)=1$, so $\mu(B_1)=r$. The recurrence gives measurability and $\mu(B_m)=r^m b^{\lfloor m/2\rfloor}$. The same calculation gives $[B_1:K]=r$ in `first_index`.

The separate lemma `cover_first` takes representatives for a quotient of size $[B_1:K]$, choosing the identity for the trivial coset. If their images in $B_1$ separate these cosets modulo $K$, the resulting injection into $B_1/K$ is surjective by finite cardinality. The argument uses coset sets and does not require $K$ to be normal in $B_1$.

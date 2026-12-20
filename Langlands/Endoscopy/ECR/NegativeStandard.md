# Recovering standard data from a maximal negative string

`NegativePacking.recover` combines the arguments of Proposition C.5.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, pp. 177–178. It proves `NegativeStringResult` under explicit local representation-theoretic hypotheses. The indices $0,\ldots,n$ are offsets from $x$, so that the derivatives use twists $-(x+j)$, and the new positive segments are $[x,x+j]_\rho$. The tempered tails are compared as labels.

The initial occurrence is a nonzero map from the irreducible into the induction whose singleton word records the successive derivative orders $k_j>0$. We set $k_{n+1}=0$. From the supplied transpositions and the exclusion of higher leading singletons, `Transpositions.embedding` gives the inequalities $k_{j+1}\le k_j$ and an injection into the induction $N$ of the nested negative segments with the residual irreducible as tail.

In `Residual`, $R(t)$ denotes a nonzero derivative of the residual irreducible at $-(x+t)$. The hypothesis `extend` turns it and the injection into an occurrence of a further singleton behind the nested factors. `Residual.reduced` excludes this for every real $t\ge 0$. For an integral index through $n$, `noExtra` uses `PrefixRules` to contradict the given highest order. The index $n+1$ is excluded by the stopping hypothesis. Every remaining offset is positive and differs from $z+1$ for each nested endpoint $z$. Thus `noDistant` can move the singleton past each factor and use maximality of $x$. This also handles nonintegral offsets.

`Comparison` supplies an ordered residual list, an opposite embedding predicate, detection of a derivative at its leading segment on the chosen line, and the exchanges for nested or differently labelled segments. By `Line.first` and reducedness, `smallStarts` shows that every residual segment on this line starts below $x$.

The two isomorphisms in `Comparison` implement the MVW identifications on the irreducible and on $N$. `onto_of_dual` transposes the injection on smooth duals and transports the resulting surjection. Its source is the positive induction with residual irreducible tail. `Comparison.orderedQuotient` precomposes with the supplied surjection induced from the residual standard module. It applies `Line.order` to the quotient predicate using the positive exchange hypothesis. This gives a quotient of the ordered induction with tempered tail $\tau'$ and precisely the combined multiset. The uniqueness hypothesis for such quotients identifies $\tau=\tau'$ and
$$
m=m'+\sum_{j=0}^n (k_j-k_{j+1})[x,x+j]_\rho.
$$
The construction leaves the realization of these hypotheses by specific classical parabolics and the Langlands classification as separate inputs.

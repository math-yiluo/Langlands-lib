# Recognizing an irreducible summand of a block trace

This is a criterion for extracting a block from the character description of an Arthur parameter as in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.5. It works for any group $G$ and complex matrix representations. For a multiset $M$ indexing representations $B_i$, `TraceSummand M B P` means that for some actual matrix representation $Q$ one has
$$
  \sum_{i\in M}\operatorname{tr} B_i(z)=\operatorname{tr} P(z)+\operatorname{tr} Q(z)
  \qquad(z\in G).
$$
The multiplicities in $M$ matter. No semisimplicity of $Q$ is required.

`TraceSummand.iff_member` proves that if $P$ and the $B_i$ occurring in $M$ are irreducible, this condition is equivalent to equality of the trace of $P$ with that of some $B_i$ in $M$. For necessity give the source the discrete topology, making every matrix representation continuous, and use `weilExactTrace_separates` to recover equality of the sums of Jordan–Hölder coefficients. The coefficient at the class of $P$ on the right is one plus a nonnegative integer. Hence some $B_i$ contributes there, and its irreducibility gives equality of the coefficient vectors. Evaluating their traces gives the claim. For sufficiency remove one such occurrence and realize the remaining trace as a matrix representation by repeated direct sum, starting with the zero-dimensional representation.

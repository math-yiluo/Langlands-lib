# Detecting the full centralizer by dimension

`virtualEndRank` proves `VirtualEndRankStatement`. Set $B=L\otimes_{\mathbb Q}M$ and $U=B^n$. Use `extendCentralAction` to obtain an injection of $B\otimes_M C$ into $\operatorname{End}_B(V)$ whose surjectivity is the desired range condition.

As vector spaces over $M$, $C$ and the endomorphisms of $M^n$ have equal dimensions. Extend a linear equivalence to $B$ and apply `virtualProjectiveEnd`. This identifies the source of the injection linearly with $\operatorname{End}_B(U)$. By `virtualEndEmbedding`, $U$ embeds in $V$. When the range condition holds, apply the same argument to the inverse to embed $V$ in $U$. Comparing dimensions over $L$ yields the equality.

Conversely, equality makes the injection of $U$ into $V$ an isomorphism. Transport the original injection on endomorphism spaces along this isomorphism. It is now an injective endomorphism of an Artinian module, hence is surjective. Finally, the $B$-linear isomorphism gives the stated compatibility with the scalar action.

# Splitting an unramified algebra by evaluation over a domain

Let $B$ be formally unramified and essentially of finite type over $R$. For an $R$-algebra $S$ and $\varphi:B\to S$, `exists_evaluation_element` gives $e\in S\otimes_R B$ with $\varphi_S(e)=1$ and $ex=e\varphi_S(x)$ for every $x$, where $\varphi_S$ is the scalar extension to $S$. This follows from `GraphIdempotent.exists_isGraphIdempotent` by commuting the tensor factors.

Suppose $S$ is a domain. A distinct evaluation vanishes on $e$, since a nonzero value would allow cancellation in the displayed multiplication identity and force the evaluations to agree. When there are finitely many maps, summing the graph idempotents with arbitrary prescribed coefficients gives a preimage of any tuple under `embeddingEvaluation`.

If $B$ is finite free and its rank is at most the number of maps, `unramifiedEmbeddingEquiv` identifies $S\otimes_R B$ with the product of copies of $S$ indexed by the maps. The scalar extension and the product are finite free over $S$. Their ranks are respectively the rank of $B$ and the number of maps. The surjection is therefore bijective by `OrzechProperty.bijective_of_surjective_of_finrank_le`.

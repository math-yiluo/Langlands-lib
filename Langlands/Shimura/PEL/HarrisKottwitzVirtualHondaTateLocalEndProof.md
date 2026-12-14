# Endomorphisms over the extended coefficient ring

`virtualLocalEnd` proves `VirtualLocalEndStatement`. Write $B=L\otimes_{\mathbb Q}M$. The given map $F$ makes $V$ a $B$-module, and the centrality of the image of $M$ in $C$ makes each $F(1\otimes c)$ linear over $B$. Extend this action to a $B$-algebra map $G$ from $B\otimes_M C$ to $\operatorname{End}_B(V)$.

The proof uses the surjection $q$ sending $a\otimes c$ to $(a\otimes1)\otimes c$. It is onto because the $M$-scalar in a pure tensor can be moved into $C$. The composite of $q$ with $G$ gives $F$ on the underlying space, so faithfulness of $F$ implies injectivity of $G$. Every $B$-linear endomorphism restricts to an $L$-linear endomorphism commuting with $M$, hence is realized by $F$. This proves surjectivity of $G$. Conversely, an operator commuting with $M$ is $B$-linear by tensor induction, so surjectivity implies the stated range condition.

The field $M$ is separable over $\mathbb Q$, so $B$ is reduced and Artinian, hence semisimple. Thus $V$, finite over $L$, is finite projective over $B$. Use the two embeddings into $W$ to make it a $B$-algebra. Cancel the intermediate scalar extension in $W\otimes_B(B\otimes_M C)$ and apply `virtualProjectiveEnd` to obtain the endomorphism algebra of $W\otimes_B V$. A finite basis gives its matrix description.

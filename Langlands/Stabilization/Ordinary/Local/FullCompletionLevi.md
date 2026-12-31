# Proper Levi subgroups and elliptic tori at a full place

Arthur, *A stable trace formula III*, §7, pp. 97–98, compares a global chain $T\to M\to G$ with its local versions at places where the completed splitting algebra is a field. `FullCompletionLeviStatement` gives the cocharacter calculation underlying this comparison. It is derived from finite Galois descent for cocharacters and the identification of the full decomposition group with the global Galois group.

Let $E/F$ be a Galois extension of number fields, let $T$ be an $F$-torus split by $E$, and let $v$ be a finite place of $F$ with a unique extension to $E$. Set $L=F_v$. Extension of scalars gives a bijection from the $F$-cocharacters of $T$ to the $L$-cocharacters of $T_L$.

Consider $T\xrightarrow{i} M\xrightarrow{m}G$ over $F$ and $T_L\xrightarrow{j}N\xrightarrow{n}H$ over $L$. Suppose that, over a further field extension $K/L$, isomorphisms on the two groups in each chain commute with the arrows and match the given maps from the same torus. Then

* $m$ fails to be an isomorphism exactly when $n$ does.
* Every $F$-cocharacter of $T$ has central image under $i$ exactly when every $L$-cocharacter of $T_L$ has central image under $j$.

For Levi inclusions the first test is properness. For maximal torus embeddings the second is the rational cocharacter test used in `Langlands.Stabilization.Geometric.Descent.EllipticEmbedding`. The two tests apply even to general arrows of group schemes. The statement does not deduce that the arrows are Levi or maximal torus embeddings.

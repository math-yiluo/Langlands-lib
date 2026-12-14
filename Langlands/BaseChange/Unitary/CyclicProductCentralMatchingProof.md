# Interchanging central averages and cyclic orbital integrals

Write $P$ for the ordered product and $U$ for the twisted orbit map. Compact realization of ordinary conjugations makes the ordinary orbit $B$ of $P(\delta)$ compact. Its orbit map is a closed embedding, so `isClosedEmbedding_twistedOrbitFunction_cyclicProduct` gives the same property for $U$. The cyclic product identity gives $P(U(q))\in B$ for every coset $q$.

Let $S$ be the topological support of the upper test. A nonzero value of $\varphi(t(a)U(q))$ forces $s(r(a))$ into $P(S)B^{-1}$. Its preimage $C$ under $s\circ r$ is compact. Then $U(q)$ lies in $t(C)^{-1}S$, again a compact set with compact preimage. This bounds the joint support in a compact rectangle, so the continuous integrand is integrable. `orbital_average` applies Fubini to interchange the integrals. The lower case uses the identity product map and the translates $s(a)$.

For fixed $a$, test the original pairing against $x\mapsto q(s(r(a))^{-1}x)$. Centrality preserves the class function condition. Left invariance of both measures gives the pairing for the two translated tests. Applying `cyclicProductClassMatching` at each parameter leaves the lower orbital integral evaluated at $r(a)$. Transporting the parameter measure by $r$ and using its specified scaling gives the factor $d$.

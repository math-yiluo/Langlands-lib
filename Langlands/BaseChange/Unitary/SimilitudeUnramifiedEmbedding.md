# Embeddings at a common unramified place

Let $M/k$ and $L/k$ be cyclic extensions of number fields, with places $q$ and $w$ unramified over the same finite place $v$. Write $m=[M_q:k_v]$ and $l=[L_w:k_v]$. In the p-adic realizations of `UnramifiedUnitNorm`, the absolute ramification indices of the base and upper fields agree. Thus `LocalClassField.unramifiedNormMembership` identifies membership in each `LocalClassField.normSubgroup` with divisibility of the normalized order by the corresponding degree.

If $m$ divides $l$, every norm from $L_w^\times$ has order divisible by $l$ and hence by $m$. It is therefore a norm from $M_q^\times$. Both completed extensions are finite and abelian by `FiniteExtension.local_finite` and `completion_isAbelianGalois`. The [local norm comparison](../../ClassFieldTheory/Local/NormEmbedding.md) `ClassFieldTheory.Local.algHomOfNormSubgroupLE` converts this reverse inclusion into a $k_v$-embedding $M_q \to L_w$ by comparing their images in an algebraic closure.

Under the two `IsUnramifiedFieldAt` hypotheses, every place of $L$ above $v$ equals $w$. Composing $M \to M_q$ with the completed embedding gives the component map at each such place. The inverse of `finiteTensorMap` carries their product to $k_v \otimes_k L$, and the tensor commutor gives the required map $M \to L \otimes_k k_v$.

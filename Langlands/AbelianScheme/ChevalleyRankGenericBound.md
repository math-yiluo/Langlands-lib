# Spreading a bound on the generic affine rank

`Langlands.AbelianScheme.ChevalleyRankGenericBoundStatement` assumes
`ChevalleyRanksWellDefinedStatement`. Let $R$ be a domain of finite type over
$\mathbb Z$, and let $G$ be a smooth commutative group over $\operatorname{Spec}R$
with geometrically connected fibres. If the generic point belongs to the locus
of geometric affine rank at most $n$, there is an open neighbourhood of it
contained in this locus. The locus uses `chevalleyRankLocus`, so membership
is witnessed by a geometric fibre and a Chevalley quotient.

This is an internal reduction for the affine-rank assertion of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Lemma 5.6.3. It isolates the generic
neighbourhood needed on integral affine bases of finite type over the integers
when using noetherian induction. The specialization inequality is separate.

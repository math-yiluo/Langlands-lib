# Iwasawa measures in Levi and radical coordinates

`PrincipalCuts.exists_iwasawa` takes second countable local groups $G,M$
and a continuous homomorphism $i:M\to G$. It assumes that
$(m,u)\mapsto i(m)u$ is a homeomorphism from $M\times U$ onto $Q$, that
$U$ and $Q$ are closed subgroups of $G$, that the
Levi image normalizes $U$, and that $G=QK$ for a compact subgroup $K$.
It keeps the Haar measures of $G$ and $M$ fixed.

The proof pushes the product of the Levi and radical measures onto $Q$.
As in the block calculation `TwistedVanDijk.parabolicHaar_isHaarMeasure`,
left translation by the element with coordinates $(m_0,u_0)$ becomes

$$ (m,u)\longmapsto (m_0m, i(m)^{-1}u_0 i(m)u). $$

This preserves product measure by the skew product lemma. Finiteness on
compact sets and positivity on open sets follow from the homeomorphism.
`CompactFactorization.exists_pos_eq_smul_map_mul_prod` now gives the
ambient Haar measure up to a positive scalar. The proof absorbs that scalar
into the measure on $K$, then reassociates the product to obtain the convention
$dm\,(du\,dk)$ used by `ParabolicChart.Iwasawa`.

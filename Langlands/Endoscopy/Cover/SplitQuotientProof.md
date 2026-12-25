# Proof of quotient descent and pullback recovery

`splitQuotient` proves `SplitQuotientStatement` in `Langlands.Endoscopy.Cover.SplitQuotient`. The group diagram comes from Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Construction 2.3.3 and the first implication in Proposition 2.4.2. We write $d:A\to H$, $r:H\to G$, $j:U\to H$ and $i:U\to A$ for the two projections, the inclusion of the relation subgroup and its normal lift.

The canonical map $a\mapsto([a],d(a))$ has trivial kernel because $di=j$ is injective. If $([a],h)$ is in the pullback, then $d(a)^{-1}h=j(u)$ for some $u$. Now $ai(u)$ maps to this pair. Centrality in the quotient follows by lifting its elements to $A$.

The composite $di$ is a closed embedding, hence proper. Since $A$ is Hausdorff, $i$ is proper as well. Its image is closed, so the quotient is a Hausdorff locally compact topological group. The injection of the compact kernel is a closed embedding. The descended projection is an open quotient map since its composite with the quotient map is $rd$, itself an open quotient map.

`compactKernel_proper` proves properness of $d$ directly. The saturation of a closed set is its product with the compact kernel and is therefore closed. The quotient topology makes $d$ a closed map. Each fiber is compact by translation. The canonical map to the pullback is continuous and its composition with the second projection is $d$. The pullback is Hausdorff, so the canonical map is proper. As a continuous closed bijection it is a homeomorphism.

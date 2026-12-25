# Recognizing the real pushouts

`Langlands.Endoscopy.Cover.realPushout` proves `RealPushoutStatement`, the change of kernel used in the real comparisons of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.9, Proposition 2.9.3 and Corollaries 2.9.4–2.9.6.

For `pushoutOfCompactTarget` write $i:K\to A$ for the kernel of the source extension and $p:K\to B$ for the change of kernel. The relation subgroup of $B\times A$ is the image of the graph of $k\mapsto p(k)^{-1}$ under the closed embedding $1_B\times i$. The graph is closed by continuity and the Hausdorff property of $B$, so the quotient is Hausdorff. The projection is open by passing through the product and quotient maps. Its new kernel is compact and embeds as a closed subgroup.

The lift of the given map to the pushout fixes the quotient and the new kernel. Hence `coverMap_bijective` applies. Its composite with projection to the base is proper by `compactKernel_proper`, so the lift itself is proper. It is consequently a homeomorphism.

An element killed by the original comparison belongs to the original kernel. Injectivity of the kernel map therefore gives injectivity of the whole comparison. Finally apply `pushoutOfCompactTarget` again with target the finite pushout and comparison the composite with the finite pushout map. The compact pushout theorem supplies the required topological exactness of this target.

# Weyl pushforward on an ordered slope chamber

Let \(F\) be a nonarchimedean local field and \(T\) a rational maximal torus
contained in the block Levi \(M\) of an ordered block shape. Start with
measures on the source and target of the ordinary Weyl map satisfying
`WeylTorus.HasOrdinaryLocalPushforwards`. Restrict the torus coordinate of
the source to the ambient regular points in the slope chamber by pulling
back the source measure along the inclusion. The restricted map pushes
this measure forward to the target measure restricted to its image,
multiplied by \(|N_M(T)/T|\).
`CompactJacquetSlopeWeylMeasureStatement` states this measure identity.

The chamber inclusion is an open embedding. The proof pulls back each
ordinary local branch to the chamber. Injectivity on the original branch
identifies the preimage of the smaller branch image inside that branch
with the part of its domain in the chamber. Restricting its pushforward
identity therefore gives the smaller branch identity. Second countability
gives a countable subcover of branches, so
`map_eq_smul_restrict_range_of_locally` applies with the fiber cardinal
from `compactJacquetSlopeWeylFibers`.

The restriction to these regular torus points is the measure calculation
for Clozel's \(P_m=P\) region in the general linear case. See Laurent
Clozel, *The fundamental lemma for stable base change*, Duke
Mathematical Journal 61 (1990), §2.1, pp. 259–262.

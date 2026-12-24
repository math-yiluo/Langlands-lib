# Restricting the component packet hypotheses

`StarComponentInputsStatement` is a degree restriction lemma for the scalar induction of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Corollary 6.5.2 and §7. If the cap $N$ contains the degree of $G$, both `PacketInput G` and `ComponentTemperedInput G` pass separately to `StarBounded.cut N L`. For the latter this retains the character identities, component temperedness of the support, bijectivity onto that support and descent of the pairing.

The structure `StarComponentInputs` records additional data used in the ordered application on one system. It includes pairing bijections, an assigned Aubert family, the top and residual endoscopic relations, normalization with residual scalars, multiplicity freeness and compatibility of the operators. The restriction lemma concerns the first two packet hypotheses alone.

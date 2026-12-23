# Restricted coordinates of a unitary Levi

Fix a standard flag with cuts $c$ for a quasi-split unitary group of either parity, and let $L$ be its type A Levi in absolute coordinates. Write $\chi_i$ for the restriction of the standard coordinate $e_i$ to the split centre. The finite set `UnitaryBlocks.fiber L χ` consists of the indices $i$ for which $\chi_i=\chi$.

`UnitaryBlockGeometryStatement` describes these fibres and the associated central cocharacters. Equality of two restrictions is equivalent to equality of their cut labels. A restriction vanishes precisely at label zero. Both tests hold also for the coordinate functions whose domain is the split centre itself. Reversing the index negates the restriction and the corresponding signed block cocharacter.

Each initial general linear interval gives a positive weight, where positivity is tested on the Levi level. The positions in that interval parametrize the entire fibre of this weight. The signed cocharacter for any index in the interval is

$$\sum_{j\text{ in the interval}} (e_j-e_{j^{\mathrm{rev}}}).$$

The positions in the middle interval parametrize the zero fibre. In particular the statement permits an empty middle interval.

This geometric step is used to compare the block parameters with the central correction in AGIKMS, Appendix A.6, Lemma A.6.1. It follows from the type A description of the split centre, where coordinates are constant on equal labels and opposite on reversed indices. The level itself separates labels.

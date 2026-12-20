# Common coordinates for block twists

In the endoscopic comparison in AGIKMS, §§1.5–1.6 and 5.4, a twist acts by a Weil character on a whole Arthur block. Restriction to the diagonal Weil representation and restriction to the Deligne factor serve different purposes. This module derives both the full comparison of `LocalFactors` and the ordinary diagonal comparison of `LocalAubertWeil` from twists of Arthur classes.

## Comparing indices

`PacketTable.BlockModels` fixes a family of matrix representatives on one group $V$. It identifies each index's Weil group with $V$ and compares every block by one change of basis for all $(w,d,a)$, where $d$ and $a$ are in the two special linear factors. `BlockModels.trace` gives the trace of the table block in these coordinates by invariance under conjugacy. No faithfulness of the catalog is assumed.

Suppose the class of each twisted representative agrees with the twist by a continuous character of relatively compact image. The equality includes dimensions. After identifying them, equality of Arthur classes gives a matrix intertwiner. The linear map associated to the scalar matrix times the original action is the character value times the original linear map. This proves the full twist formula in the common coordinates. `BlockModels.weilTwists` composes the source comparison, this intertwiner and the inverse target comparison. The Weil identification is the source identification followed by the inverse target identification. These maps give `PacketTable.WeilTwists`, including the comparison at $w=1$.

## The two catalogs

For the quadratic case, `BlockModels.ofQuadratic` uses the pullback, boundedness of the self-dual character and class equality in `ECR.WeilCatalog`. It requires a comparison of the table with representatives of that catalog on the quadratic Weil subgroup.

For the ordinary case, `OrdinaryCatalog` requires agreement of the table classes at every index with specified representatives and a twist equality on the full Arthur classes for the specified pullback. `OrdinaryCatalog.models` uses the identity Weil identification at each nonunitary index. Thus `OrdinaryCatalog.weilTwists` applies the common comparison. `OrdinaryCatalog.blocks` evaluates the same intertwiner on the diagonal determined by the Weil norm. Its inverse intertwines the twisted block's diagonal representation with the twist of the original diagonal representation. This supplies the representation equivalence in `OrdinaryBlocks` for any such norm.

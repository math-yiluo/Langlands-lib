# Block names from a tensor catalog

`MixedCatalogNamesStatement` assembles the block data for the auxiliary parameter of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–137. It uses `MixedTensorNamesStatement` and `MixedTensorParityStatement`. The remaining inputs are a realized packet case, a tensor catalog, packet coordinates, and the comparison of catalog and matrix determinants on ordinary towers.

The result provides `MixedKeys.Names` together with tensor trace formulas for all relevant labels at all keys with compatible Weil coordinates. The permutation of names is the catalog exchange. The catalog shape of each named block is given by one Weil index for its label and the two specified lengths. These conclusions keep the choice of labels compatible with the subsequent change of rank and exchange of the special linear factors.

In particular, over an ordinary tower each inducing label has a determinant character whose square is trivial. For any multiset of allowed blocks the catalog determinant is the product of these characters raised to the products of the two lengths, with multiplicities. The claim places no determinant constraint on a quadratic tower.

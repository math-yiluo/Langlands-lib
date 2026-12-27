# The bounded Jacquet tower for the even predecessor

`MixedPairTowerStatement` puts the two-copy insertion of [AGIKMS, §7.6, step (c)](https://arxiv.org/abs/2410.13504v3) and the other bounded insertions on one packet family. It is an internal consequence of the table, segment and support statements.

Take the cut at the degree of the ambient group. The packet input is for this cut, while the tempered component and pairing data are for the original system. The coordinates, catalog, absent-transfer tests and geometric hypotheses refer to the chosen table. At length `d ≥ 2` we assume the four operators satisfy the pair derivative law, the shortened column is nonzero on every atom and the specified presentations exist for raising, shortening and removing the pair in the family.

`MixedPairTower.Result` keeps the family scope and its component system together with the actual degree formula and a bounded segment with those four operators. The weight uses the rank function of the table and the cap is the ambient degree. The shortened column has multiplicities at most one in range. Any other insertion with the indicated raising presentations satisfies `Within` on this same family. The cuspidal derivative conclusion at each length `e ≥ 2` requires finite induction at that length.

# Negative Jacquet expansions in the almost supercuspidal case

This is the negative-exponent consequence of Definition 7.2.1 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.2, for the packet data in `StarInitialRows`. If a coefficient of the Jacquet vector is nonzero, positivity and the actual multiplicity formula give a Levi and a constituent. The Levi comparison realizes this occurrence at a maximal parabolic. The twist criterion `JacquetTwistOccurs.exponent_zero` forces its real exponent to vanish. For a nonzero exponent this proves that the entire vector vanishes.

`JacquetExpansion.empty` supplies the zero expansion. It uses an empty indexing type if the rank occurs and the no-parabolic alternative otherwise. `NegativeModels.expansion` transports the group and model identifications, checks the specified rank and applies the argument at $-(d-1)/2$ for $d\ge 2$.

# Computing the twisted trace on the spherical line

`BorelData.sphericalTrace` proves `BorelData.SphericalTrace`. By van Dantzig's theorem the group has a neighborhood basis of open subgroups. The embedding into the principal series takes level-fixed vectors to level-fixed vectors. Composing with evaluation at the identity gives an injective functional on the fixed space by the Iwasawa decomposition (`eval_one_ne_zero_of_mem_fixedVectors`). Thus that space has dimension at most one.

Left invariance puts the image of the integrated operator composed with the twist in the fixed space. There the twist acts as the identity, and `Hecke.integratedAction_intertwiner` transfers the scalar action from the principal series through the embedding. Admissibility permits computing the finite-rank trace on this space by `FiniteRankEnd.trace_eq_subspace`. The result is the scalar times the dimension, which is one in the nontrivial case and zero otherwise.

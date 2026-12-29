# Absolute words on the reference action

These are two elementary reductions for the reference pinning in the normalization problem of Mœglin–Waldspurger I.6.3 (13), p. 164.

`AbsoluteWord.InversionLength` asks for products in fixed letters indexed by absolute roots, of length the number of positive roots with negative sign. This is the length property expected of a reduced word. The definition imposes no particular ordering of the inversions. The projection of an absolute section pulls back signs from the common orientation. Every element of the reference action preserves signs, so the length of the product is zero and the word is the identity. Transport by the given homomorphism proves `Projected.reference`. This argument concerns the reference action, which need not agree with the placed action.

`WordFrame.OnRootGroups` tests the action on the two unipotent subgroups in a rank one map from $\mathrm{SL}_2(K)$. It transforms their parameters by a specified field endomorphism. Transvection induction gives the action on every matrix. Reading the diagonal entries now gives the action on coroot parameters. For the identity endomorphism the action fixes each rank one image pointwise. If these images generate, subgroup closure induction proves triviality on the entire group. Both the product length condition and generation are explicit inputs.

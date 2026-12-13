# Weyl discriminant in the coordinates of a Cartan slice

`cartanSliceWeight R B i` restricts the complex weight of a sorted weight basis vector to the real Cartan directions, using `cartanSliceRestrictForm`. This identifies the labels used for radial differential equations with the forms defining Cartan root characters.

For a θ-stable Cartan and $g$ in its Cartan subgroup, write $a_i$ for `cartanSliceAdjointEigenvalue` at $g$. Take $i$ over the negative letters of the sorted weight basis $B$. Then `weylDiscriminant_eq_sliceProduct` gives
$$
 D(g)=\prod_i (1-a_i)(1-a_i^{-1}).
$$
Thus `isRegular_iff_sliceEigenvalue_ne` detects regularity by the inequalities $a_i\ne 1$. The normalization in `norm_sliceProduct` is
$$
 \left|\prod_i(1-a_i)\right|
 =\sqrt{|D(g)|}\sqrt{\prod_i |a_i|}.
$$

To prove the correspondence, transport the slice basis vectors back to the complexified Lie algebra. The weight equation on real Cartan vectors puts them in the root spaces of the restricted forms. Conversely, a nonzero root vector transported into the chart has a nonzero coordinate in the basis. `weight_eq_of_basis_repr_ne_zero` identifies the corresponding weight with the complexification of that root. The negative letters have distinct nonzero labels by the line condition of the sorted basis. Their labels form a positive system in the sense of `IsCartanPositiveSystem`, choosing the negative side of the ordering functional. Indeed, the real part of each complexified root on the ordering element is nonzero by the zero-weight condition. This functional changes sign on opposite roots and adds on sums, giving the partition and closure conditions.

The scalar action `complexAdjoint_eq_cartanRootCharacter_smul` on each root line identifies $a_i$ with the corresponding root character. Reindex `weylDiscriminant_eq_rootProduct` by the negative letters to obtain the displayed product. Each $a_i$ is nonzero, so $|1-a_i^{-1}||a_i|=|1-a_i|$. Multiplying and taking square roots proves the normalization, including at singular elements.

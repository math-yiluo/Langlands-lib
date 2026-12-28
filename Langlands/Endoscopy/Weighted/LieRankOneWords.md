# Rank one products under restriction of a Lie splitting

The change of covers used for the normalization comparison motivated by Mœglin–Waldspurger I.6.3 (13), p. 164, requires lifting the two pinned products in the Lie splitting. Here is a derived group argument based on the rank one presentations of these products.

`RankOneWords` specifies homomorphisms from $\mathrm{SL}_2(K)$ into the group of the Lie splitting and lists giving the two products in pinned coordinates. The coroot terms use the diagonal matrices with entries $t,t^{-1}$. The normalizer terms use the reflection with first row $(0,1)$ and second row $(-1,0)$. The presentations are hypotheses. No reducedness of the reflection list is needed.

Over a characteristic-zero field, $2$ is nonzero and its square differs from one. Mathlib's `Matrix.SL2.commutator_eq_top` therefore places all elements of $\mathrm{SL}_2(K)$ in its commutator subgroup. Mapping commutators, multiplying the terms of the lists and undoing the pinning conjugation by normality put each product in the commutator subgroup of the target.

For a restriction whose group injection contains that subgroup in its range, `lift` factors each entire rank one homomorphism through the injection. `restricted` uses the identical lists in the smaller splitting. Applying the injection to the new products recovers the old ones. For coroots the offset commutes with the stabilizer element. For normalizers conjugation by the offset cancels its inverse in the change of word. Injectivity gives the required equalities in the smaller group.

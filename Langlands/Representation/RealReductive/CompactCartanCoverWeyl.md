# Compact Weyl groups under a finite central covering

To compare the Weyl sums in the descent of the Blattner model, one needs an identification of the indexing groups and their actions on weights. The setting is that of finite central descent in Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 9.20, printed pp. 310–311. The compact Weyl group is the normalizer modulo the centralizer as in §IV.9, printed p. 101.

For connected groups the compact Cartan subgroup is the pointwise stabilizer of its Lie algebra under the adjoint action. Equivariance and bijectivity of the differential identify the Cartan subgroup upstairs with the full inverse image of the Cartan subgroup downstairs. Surjectivity then gives the corresponding inverse image identity for the normalizers and the surjectivity of `normalizerProjection`.

Within each normalizer, the kernel of conjugation on the compact Cartan subgroup is precisely that subgroup. Indeed, commuting with all Cartan exponential lines forces the adjoint action to fix the generators by uniqueness. Conversely every element of the compact Cartan is an exponential there, so fixing all generators suffices. The two kernels therefore correspond by inverse image. The quotient map is injective by this kernel comparison and surjective by lifting representatives. This yields `weylEquiv`.

Finally, the differential conjugates the restricted adjoint maps on the two Cartans, so their determinants are equal. Using inverse adjoint maps gives `weylAct_formEquiv`, the compatibility of the action on forms with pullback.

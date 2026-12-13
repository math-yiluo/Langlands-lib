# Satake transforms of spherical expansions on product Levis

`levelCombination` is a finite linear combination of double coset indicators at a common compact open level. It is bi-invariant at that level because the invariant functions form a submodule. The ambient Satake formula `satakeTransform_levelCombination` follows by linearity at an unramified character.

For the Levi, take an unramified torus character expressed as the pullback of a product character through the torus chart. After applying `leviSatakeTransform_sum` to the finite expansion, each summand factors pointwise by the matching double coset formula. The product integral formula then applies. Composition with the inverse torus chart recovers the product character, whose restrictions give exactly the supplied characters on the factors.

In `leviSatakeTransform_sum_middle` each coefficient acquires the Satake value of the smaller similitude double coset. In `leviSatakeTransform_sum_multiplier` it acquires the multiplier torus integral. In both formulas the remaining product consists of the Satake values of the leading linear blocks.

# Central lowering through a shifted translation layer

For a paired real theta-stable parabolic, let the grading be constant exactly on the blocks of $B$ and strictly decrease with the block index. Use the paired matrix description of the parabolic and of its Levi projection, with the grading negated by the pairing involution. Let $\alpha$ be a Levi Lie character taking value $c_a$ on the projection of each diagonal unit in block $a$. `translationScalarTwist` adds a character times the identity to a Lie action.

`RealSegmentTranslationLayerLoweringStatement` concerns the finite translation tensor with this scalar twist through the Levi projection. Suppose a target character $\chi$ differs from the normalized character with parameter
$$
c_{\operatorname{block}(i)}+w_v(i)-\rho_i
$$
for each tensor index $v$ of height $r$ whose weight is weakly increasing within every block. Then `CoinductionCenterLowers` holds from the space of height at least $r$ to the space of height at least $r+1$ for the twisted action.

This applies the finite filtration argument in Mœglin–Waldspurger I.7. On the height quotient the original action factors through the Levi by `realSegmentTranslationLayer`. Adding the character preserves stability and makes the same quotient map intertwine the twisted actions. Its kernel is the next height space inside the current one. The nilradical congruence for the center is `blockRealCenterProjection_eq`.

To apply `thetaParabolicFiniteLayer`, consider any nonzero Lie subquotient of this twisted Levi layer with scalar character. In `layerFactorProjectedCharacter`, subtracting $c_a$ times the vector from the action of the twisted diagonal unit recovers the original diagonal action. `realSegmentTranslationLayerFactors` therefore computes the transformed character using one tensor coordinate of height $r$. Since the shift is constant within a block, the real monotonicity of the shifted weight implies monotonicity of the original weight. Transport back to the Levi and `blockRealInfinitesimalParameter_eq` give exactly the excluded normalized character. Thus every such subquotient is separated from $\chi$.

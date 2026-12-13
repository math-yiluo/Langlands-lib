# Infinitesimal characters of cohomologically induced translation factors

`realSegmentTranslationLayerCharacter` computes the character needed for the projection in Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.7, pp. 631–633. The input is a nonzero finite-dimensional twisted parabolic module $W$ with trivial nilradical action and scalar Levi central action. The blocks are the grade fibers in decreasing grade order. A subspace of the height $r$ layer maps onto $W$, with compatibility for diagonal units up to a scalar $c_b$ on each block $b$. This scalar includes the inducing twist.

There is a single index $v$ of height $r$ with signed occurrence weight $w$ weakly increasing within each block. For every degree and every module realized by cohomological induction from this twist, the ambient center acts through `realPairedNormalizedCharacter` with parameter
$$
\lambda_i=c_{\operatorname{blockIndex}(i)}+w_i-\rho_i.
$$
The theorem requires a witness of cohomological induction for the asserted character action. It makes no nonvanishing assertion.

The proof uses `blockRealLeviLie` and `blockMatrixInclusion_basis` to identify a Levi diagonal matrix unit with the parabolic diagonal unit. Transport of the center along the Lie equivalence uses `lift_enveloping_apply`. Then `realSegmentTranslationLayerFactors` computes the matrix character and supplies $v$. Pulling the character back to the actual Levi and applying `blockRealCohomologicalInfinitesimalCharacter` gives the displayed formula.

# Inertia and the coefficient algebras of the Kottwitz chart

`InertiaFixed` asks that every evaluation of an algebra over the rational completion into the chosen algebraic closure be fixed by absolute inertia. The purpose is to verify the unramified hypotheses when passing to field factors in the comparison of Clozel (1990), §6.1, pp. 282–285.

The condition passes to quotients by precomposing the evaluation. It passes to tensor products by restricting an evaluation to each tensor factor and then applying additivity to sums of pure tensors.

For an unramified number field completion, the proof compares powers tending to zero under the embedding to detect the integers. This gives the equivalence of the canonical valuation with the place valuation. Surjectivity of the normalized valuations then gives equality. The prime has order one by the ramification formula. These calculations adapt `KottwitzGeometricChartProof` and `KottwitzSplitChartFactorConcordance` to both the totally real field and the CM field. The given Frobenius extension has ramification index one by hypothesis. In each case `inertia_fixes_image_of_unramified` applies.

Conversely, `ramification_eq_one` identifies a finite p-adic field with the image of its embedding, applies the inertia criterion to the image and transports the ramification index back across the equivalence.

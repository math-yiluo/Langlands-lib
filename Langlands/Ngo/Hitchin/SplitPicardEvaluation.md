# The two split Picard formulas from geometric evaluation

`SplitPicardEvaluationStatement` is a derived reduction for the use of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73, in §5.5, p. 98. It concerns the component formulas on geometric curves with specified markings.

## Hypotheses

Use a smooth proper family of geometrically connected curves of relative dimension one. Take a finite toral cover that is étale and surjective over the regular open, a finite étale surjective outer cover, and finite Weyl and outer groups. The action on the toral cover is simply transitive over the regular open, and the deck sections give a splitting. Take a smooth affine commutative group and its smooth relative identity component with compatible regular torus charts. The full chart respects the deck action and satisfies `HasDiscCentre`.

The order of the Weyl group is invertible over every field point of the base. Over every algebraically closed field point, for each parameter with nonempty regular open, assume existence of a torus evaluation respecting the deck action and extending the full chart.

The reduction takes as premises `DiscBranchStatement`, `RotatingBranchStatement`, the six inputs to `MarkedTameSheetsStatement` (disc parameter, disc sheet, tame branch extension, sheet centre, neutral division and sheet rotation), `MarkedTameSheetsStatement` itself and `MarkedPicardSheetsStatement`.

## Conclusion

For every algebraically closed coefficient field, `SplitPicardFormulas` holds. For every geometric parameter, regular mark, pair of lifts and split cameral pair, this gives `SinglePicardFormula` for both groups. The full group uses the fixed dual points subject to the reflection condition on inertia. For the neutral group one takes all dual points fixed by the component stabilizer. The formulas retain the cocharacter maps defined using the lifts.

The regular mark ensures that the regular open is nonempty. In the sheet tests the point stabilizer and a Weyl subgroup have the same image under their respective embeddings. Their orders therefore agree and divide the order of the Weyl group. This supplies the tameness needed for rotation on the branch without imposing invertibility of the order of the outer group.

# Tame sheets from integral branches on a marked component

This is a derived step in comparing the local modifications and the component groups used by Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73, and §5.5, p. 98.

## Rotation on a branch

For a cover $p$ with a group of deck transformations, `HasRotatingBranch` at $y$ over a coordinate disc specifies a finite extension $F/k((t))$ with compatible $k[[t]]$-algebra structure, tame coordinates, a primitive root and the corresponding rotation. Its degree equals the order of a generator $h$ of the full stabilizer of $y$, and this order is nonzero in $k$. The spectrum of the local integral closure of $k[[t]]$ in $F$ maps by an open and closed immersion to the pullback of $p$ to the disc. The closed point lies over $y$. The rotation restricts to the integral closure, where the induced scheme map agrees over the original cover with the action of $h^{-1}$.

## Comparison

`MarkedTameSheetsStatement` assumes the point parameter, disc sheet, tame branch extension, central representative, neutral division and sheet rotation statements. Consider a smooth proper family of geometrically connected curves of relative dimension one, a finite toral cover étale with simply transitive action on the regular locus, a finite étale outer cover with splitting, and a regular chart with `HasDiscCentre`. Take a geometric parameter and a marked component with Noetherian split cameral cover and mark over the regular locus. Suppose a torus evaluation respects the deck action and extends the chart.

Assume the rotation property on every disc of a specified support at the image of a closed exceptional point whose stabilizer comes from the Weyl group, universally in the support and the point. Then `HasTameSheets` holds. This uses the same evaluation and a single sheet for the parameter orders, extension of neutral loops, the central section values and neutrality on the kernel of reduction to components. The full list of test groups, coordinate choices and smoothness and affineness assumptions is quantified in `SplitComponent.HasTameSheets`.

The generator determines a Weyl element by the stabilizer condition. The puncture maps into the regular locus by dominance of the coordinate disc. The parameter and extension statements apply on the chosen branch, and the evaluation composed with fixed group inclusion gives the chart map for the central representative formula. Sheet rotation puts the character evaluation of integral sections in the tame torus, so neutral division applies. Existence of the rotating branches and the subsequent Picard component computation are separate assertions.

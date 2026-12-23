# Stable support from a proper model on a pointed chart

The stable comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.8.2–7.8.3 and 8.8.6, uses the support theorem on charts where the component action is available. This module separates the proper direct image argument from the action on a geometric chart.

`PerverseAction.HasPointedAction` asks for equivariant reflection about degree $s+d$, lifts of the perverse action to endomorphisms inducing an action in ordinary degree $2d$, and two tests on the corrected trivial projector. Its ordinary top must be locally free and the [free exterior action](PointedSupport.md) must hold at the generic point of each occurring support meeting the open. Here $s$ is the geometric base dimension and $d$ bounds the fibre dimensions. The lifts need not form an action on the complex.

`PerverseAction.hasStableSupportGeometry_of_proper` gives the [stable support hypotheses](StableSupport.md) under the following conditions. The geometric base is irreducible and maps flatly to the pointed base with closed upper defect loci. The open maps into the good open. The geometric total is a retract of the geometric pullback of a proper direct image of the unit from a smooth scheme of pure dimension over the finite field. The arithmetic image has filtered perverse cohomology and the geometric image has split perverse degrees in the sense of `SplitPerverseDegrees`.

The proof uses three statements as hypotheses.

* Apply [the proper ceiling](../Support/ProperCeiling.md) after geometric pullback. Ordinary cohomology preserves the retraction, so above $2d$ a split epimorphism from zero gives vanishing for the total.
* [Smooth purity](../../Geometry/Perverse/SmoothPurityProof.md) supplies purity of weight zero for the unit. Apply [support splitting](../Support/SupportSplitting.md) to the composite retraction from the proper image onto the corrected summand. This gives splitting for every simple support factor of the summand.
* The [pointed defect calculation](PointedSupport.md) gives the good bound. With [generic support geometry](../Support/SupportGeometry.md) it turns the free action at the generic point into the support condition in every perverse degree.

The construction leaves the action data and the existence of this proper model as hypotheses. It does not assert that a Hitchin stack is a smooth scheme.

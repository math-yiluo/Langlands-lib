# Product comparisons for the pointed stable support argument

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4–7.7 and Theorem 7.8.3, uses cap actions and a support filtration to study the stable part of the Hitchin direct image. The construction here gives a sufficient condition for the geometric support criterion `PerverseAction.HasStableSupportGeometry` along a specified open immersion.

## Data on the geometric total

`PerverseAction.HasStableProductModels` asks for one acting complex $H$ and one map $c:H\otimes A\to A$ on the geometric total $A$. Each chosen lift of the component action must commute with $c$. Every retract realizing the trivial character on the perverse degrees and the top ordinary degree, with projector given by the corrected average, must have `HasPointedProductModels` for this same $c$. This includes the quotient and product comparisons at the generic points of the supports meeting the open, as well as the affine weight comparisons and strict charts for nested supports.

## Descent

A finite free stalk $T$ over the exterior algebra, finite dimensional over the coefficient field $F$, has the presentation $T\simeq T\otimes_F F$. The Lean proof lifts the second factor to the required universe. The product descent statement applies to this presentation. Injectivity of the inclusion identifies the recovered action with the given action on every exterior monomial. Thus `freeInducedAction_of_projector` obtains a free induced action for any retract whose projector commutes with generators.

`HasPointedProductModels.pointed` uses the projector as a family indexed by a singleton. The equivariance of its local representatives gives precisely the commutation needed in the preceding descent. Applying `HasAmbientPointedCaps.pointed` gives the pointed caps without a further freeness hypothesis on the character summand.

## Application to support geometry

`PerverseAction.hasStableSupportGeometry_of_products` works with a geometric retract of a proper direct image from a smooth source over a finite field. Split perverse degrees pass to the retract by composing each test monomorphism with the inclusion and restricting its splitting. For each corrected stable projector, `corrected_capEnd` gives commutation with $c$. The descended caps and the trace on fibre orbits now supply the inputs to `hasStableSupportGeometry_of_caps`.

The result assumes the proper model with its dimension bounds, filtered cohomology and splitting, the good open and defect loci, equivariant reflection, the lifted actions and trace, and the stated geometric comparisons. It uses the general statements on the proper ceiling, support splitting and geometry, cap rows, filtration, product descent, lifting to retracts and splitting in a length category. Constructing the geometric data for the Hitchin fibration and proving the general inputs are separate requirements.

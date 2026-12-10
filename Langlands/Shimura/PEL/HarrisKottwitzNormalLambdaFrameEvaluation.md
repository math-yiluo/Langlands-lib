# Single-place projection in a normal transport frame

The source lift of a normal transport frame lands in the pullback of the rational coefficient cover. The generic cover comparison takes this lift to the full integral cover over the generic scheme. The full-to-single-place cover projection then gives the lift `cmHarrisTransportFrameLambdaLift`. The two descriptions agree by definition because the projection of the cover diagrams has the stage cover map as its component.

`cmHarrisTransportFrameLambdaSectionEvaluation` first compares the generic inverse image with the associated sheaf of the base-changed torsor, then evaluates in the projected source frame. Both maps are isomorphisms on the chart by the finite geometric torsor property.

`cmIntegralTraitTameLambdaGenericProjection_transportSectionEvaluation` applies the rational frame calculation to this source lift at a positive exponent. After the scalar extension unit, the projection acts on the constant module of the frame through the adjoint of the stage quotient map. The same calculation applies to either leg of a normal correspondence.

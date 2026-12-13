# Pullback on the derived Hom description of integral cohomology

The identification of the regular module under inverse image respects
composition. In the derived category this follows by combining the
underived identity with the composition law for placing a module in
degree zero. An adjunction diagram then compares the pullback on
derived direct images with applying inverse image to morphisms from
the regular module.

The map `integralDerivedHomPullback` applies derived inverse image to a morphism from the regular module to a shifted coefficient complex. It transports the regular module and the shift through their comparison isomorphisms, and then applies the coefficient morphism. The theorem `integralDerivedHomCohomologyEquiv_pullback` identifies its action with pullback on cohomology. The proof uses the unit of the derived adjunction, the conjugate of the composition isomorphism for inverse images, and naturality of the projective regular module's homology description at the point.

For coefficients placed in degree zero, the exact-functor formula for Ext identifies this construction with inverse image of the Ext class and postcomposition by the degree-zero class of the coefficient morphism. This gives `integralPushforwardCohomologyExtEquiv_pullback`.

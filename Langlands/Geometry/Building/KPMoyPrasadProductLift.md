# Comparison of depth models in unramified apartment lifts

The lift-transport premise applied to the identity automorphism relates
the chosen lift to any other lift of the same point. Apartment independence
of the minimal congruent depth groups then identifies the two groups
over \(K=F^{\mathrm{ur}}\) at every depth. In the chosen lift
`moyPrasadModel_unramifiedIntegralPoints` identifies those points with
the integral points of the scalar-extended base-field depth model.

`ParahoricBuildingData.moyPrasadDepthLie_eq_baseChange_inLift` compares
the smooth depth model defining the Lie lattice in a lift with that
scalar-extended model. Both have the same integral points, so
`IntegralModel.lieLattice_eq_of_integralPoints_eq` gives equality of the
lattices. Reflection of integral point and Lie lattice membership for
unramified scalar extension now gives the two membership equivalences
used in the descent square. The morphism between the base-field depth
models induces an inclusion of the scalar-extended Lie lattices in
the direction of decreasing depth, giving `moyPrasadDepthLie_inLift_antitone`.

`MaximalUnramified.BuildingData.centralizer_isWeaklyInduced` extends the
lift's maximal split torus to a maximal torus. Quasi-splitness identifies
this maximal torus with the split torus's centralizer. Conjugacy of
maximally split maximal tori gives an isomorphism with the torus given
by the weak inducedness hypothesis, so the lift's centralizer is weakly
induced as well.

These are the model and torus comparisons used to implement independence
of the lift in the product proof of Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Proposition 7.7.5 and proof of Theorem 13.5.1,
printed pp. 475–476. The registered book is
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).

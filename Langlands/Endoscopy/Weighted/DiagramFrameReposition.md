# Changing the coordinates of a neutral centralizer

The adjustment of a transporter in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153 before (3), allows a choice of position before comparing smaller Levis. Here the auxiliary change of coordinates is by a rational point of the neutral centralizer itself. The embedding into the original group changes, while the abstract group and the torsion point stay fixed.

`HyperspecialTwistData.Rebase.reposition` precomposes the fixed-group inclusion with an inner automorphism. Composing the open immersion in the definition of the connected fixed group with an isomorphism preserves that definition. The subgroup functor image stays the same, hence so do the geometric neutral group and the larger isotropy group.

`reposition_vector` applies the inner action to the newly transported geometric vector. Its image under the original embedding is then the prescribed vector, so uniqueness identifies it with the old transported vector. Multiplying the geometric conjugator by the rational point or its inverse proves equality of the sets of rational vectors in `reposition_orbit`.

`Family.Common.reposition` reconstructs integral comparisons using the unchanged unit test and the group bound. It retains the enumeration of survivors. `reposition_member` uses equality of the two orbit sets and proof irrelevance to identify the values selected by `Common.member`. For equal rational values `TorusAt.reposition` retains the same maximal torus map into the abstract centralizer. It multiplies the simultaneous conjugator on the left by the image of the rational point. Equivariance of the differential and the inner action on geometric points prove the two required identities.

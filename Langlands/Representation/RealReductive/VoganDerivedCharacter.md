# The zero Levi and the compact Cartan

For theta-stable data, `HasThetaStableData.zeroLeviToCompact` includes the Lie algebra of the zero Levi of the minimal parabolic into the real compact part of the original Cartan. This map is used to read off the differential of the inducing character.

The subgroup inclusions respect exponentials by compatibility of the given matrix realizations. The image of each one-parameter subgroup therefore lies in the compact Cartan subgroup. Differentiating its adjoint action on the Cartan Lie algebra gives zero, so the infinitesimal generator belongs to the self-normalizing Cartan Lie algebra. Compactness of the generator follows from the exponential criterion. Commutativity in the Cartan gives zero bracket on the real zero Levi and hence on its complexification by tensor induction.

`character_exp_derived` applies the compact exponential formula for the inducing character. If the generator belongs to the derived Lie algebra of the theta-stable Levi, the shifted weight vanishes by the theta-stable data. The character is then identically one on the one-parameter subgroup. `character_derivative_derived` deduces that the representation on the character line has zero derivative there by evaluating the difference quotients.

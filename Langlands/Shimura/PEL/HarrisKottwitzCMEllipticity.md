# Real ellipticity and the regular invariant

For an involution-preserving embedding of a CM Frobenius field, `CMGlobalEmbedding.elliptic` puts its rational generator in an elliptic maximal torus over the reals in the sense of the point count. This follows from `regularRealEllipticity` and regularity of the generator.

In each Harris signature chart the real matrix of the diagonal point is the evaluation of the rational generator. Its characteristic polynomial is the image of the reduced characteristic polynomial, which equals the generator's minimal polynomial. Each root therefore extends the chosen embedding of the center to an embedding of the Frobenius field by `PowerBasis.lift`. The Weil norm identity gives exactly the squared norm required by the spectral criterion. Evaluating at any complex embedding and using nonvanishing gives `CMGlobalEmbedding.multiplier_pos`.

The companion lemma `trivialRegularInvariant` discharges the condition of that name in `VirtualAdmissible`. For any of the field presentations in `TrivialRegularInvariant`, the finite field extension embeds over its base in the algebraic closure of the totally real field. The specified local liftability and scalar and permutation actions then give membership in the scalar subgroup by `mem_range_dualTorusScalar_of_isLocallyLiftable`. This argument only uses the hypotheses quantified in the invariant condition itself.

`CMGlobalEmbedding.regularEllipticPoint` packages the rational generator with ellipticity, regularity, positivity of the multiplier and the invariant condition.

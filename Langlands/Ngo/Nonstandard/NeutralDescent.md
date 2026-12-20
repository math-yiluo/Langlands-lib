# Neutral Picard quotients and descent of the paired comparison

This is a local reduction for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.7, using Lemma 3.9.3 and Corollaries 8.1.14 and 8.2.10. Work with two Lie orbits with cameral stabilizers and the `PicardData` and `Extensions` of [LieDescent](LieDescent.md).

`Extensions.HasNeutralKernel` specifies that the classes mapping to the identity under the component map are exactly those represented by integral points of the neutral model over the coefficient field. This is a condition on the geometric quotient. The lemma `HasNeutralKernel.neutral_eq` identifies the subgroup over the ground field by reflection of integrality. For a smooth model with geometrically connected fibres, `neutralExtensions` uses the [canonical projection](../Counting/NeutralPicard.md) and satisfies that kernel condition by construction. It requires the fixed-field condition and finiteness of both the fixed kernel and twisted groupoid in every positive degree.

For paired regular parameters in good characteristic with compatible twisting actions and the specified paired isomorphisms, `matchedLieIntegrals_iff_mass_one` gives the equivalence
$$
  \text{equality of stable Lie integrals for all matching measures}
  \quad\Longleftrightarrow\quad
  \#(\ker q_1)^{s_1}\,m_1 = \#(\ker q_2)^{s_2}\,m_2.
$$
Here $q_i$ denotes the component map, $s_i$ the automorphism on Picard points and $m_i$ the degree-one stable groupoid count. For a given pair of matching measures the kernel condition and `CameralHaar.neutral_volume_eq` identify the two volumes entering `Extensions.mass_one_eq_iff`. Its cancellation argument gives the equivalence for those measures. To pass from all measures to the product equality we produce one pair by taking a simultaneous chart, `cameralCharacters` and `torusHaar`.

`matchedLieIntegrals_of_tail` applies `PicardPowers.mass_eq_of_tail` at degree one. It assumes power trace formulas over a common embedded field for the two sequences of products and equality in all sufficiently large degrees. No independent equality of volumes or criterion for changing charts is needed. The construction of the orbits and Picard data from the paired groups, the trace formulas and the large-degree comparison remain separate geometric inputs.

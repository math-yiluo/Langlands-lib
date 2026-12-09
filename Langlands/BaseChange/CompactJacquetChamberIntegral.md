# Compact Jacquet integral on an ordered slope chamber

`compactJacquetChamberIntegral` compares the integral of a test times the
determinant-twisted character over the regular saturation of an ordered slope
chamber with the normalized Jacquet character integral of its weighted constant
term over the Levi chamber with ambient regularity. It assumes local character
values on the ambient and Levi regular sets and integrability of the two
character-weighted tests on the integration regions. The Levi integral uses
`orbitalDescentLeviHaar` and is multiplied by the ambient Haar volume of the
standard maximal compact subgroup.

For each Levi torus representative, `compactJacquetLeviWeylHaar` constructs
compatible centralizer and quotient measures from block torus Haar measures.
`compactJacquetAmbientWeylHaar` transports centralizer Haar to the ambient
torus and gives a measure-preserving chart on its regular chamber. The
pointwise comparison `compactJacquetWeylIntegrands` and change of variables
through this chart identify the ambient torus integral with the scaled Levi
integral on the corresponding orbit region. The ambient slope Weyl formula
sums over the countable set of representatives. The disjoint union of the
Levi orbit regions gives the full Levi integral by countable additivity
and integrability.

This is the single-chamber integration step in Proposition 2.1 of Clozel,
*The fundamental lemma for stable base change*, §2.1, pp. 261–262,
equations (2.4)–(2.6). The determinant weighting and fixed compact-volume
normalization enter through `compactJacquetWeylIntegrands`.

# Comparison at the spherical test by local character moments

`HasLocalCharacterMoments` uses the Borel measurable space and the chosen
Haar measure on the group of the original local tests. This choice allows
the moment formulas on the two sides to use unrelated local coordinates
and measures. `HasCharacterMoments.pullback` retains the Hilbert space,
index set and scalar functions in the moment expansion. It pulls back each
local character along the continuous group isomorphism, absorbing the
change of Haar measure into the scalar multiplying that character.

`HasLocalCharacterMoments.compare` applies to the linear and covering
families of `KPSectionTestFamily` under the local hypotheses for Cartan
replacement. Suppose the quotient traces compare with one common factor
for all regular cell combinations and every moment. Then the traces exist
and compare with that factor at the spherical index and moment zero.

The proof extracts the spectral expansions. Each linear coefficient
depends on finitely many irreducible admissible character values. For the
cover, the inverse character law on the test family lets
`IsSectionCharacter.cover` establish this dependence using genuine
competitors alone. The two resulting dependence statements and the
moment expansions supply the hypotheses of `sectionFamily_compare`.

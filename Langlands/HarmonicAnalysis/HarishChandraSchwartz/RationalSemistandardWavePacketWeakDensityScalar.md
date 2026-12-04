# The orbit density through the target opposite scalar

This module rewrites the Plancherel density at an orbit point through the
canonical opposite scalar of the target cocharacter. It is the density part
of the identification after equation (10) of Waldspurger, *La formule de
Plancherel pour les groupes p-adiques*, VI.4.1(ii), printed p. 313.
Equation (10) multiplies the pairing by γ⁻¹ µ(ω), and the identification
below it writes the pairing as j(ω) times the normalized coefficient, where
j(ω) is the round-trip scalar of the two opposite intertwining operators.
The resulting factor γ⁻¹ µ(ω) j(ω) equals γ c², because
µ(ω) = γ² c² j(ω)⁻¹. This module supplies the density side of that
computation: µ(ω) is a constant times the value of the inverse canonical
scalar j⁻¹.

`literalDynamicInducingEquiv` is the identity linear map from the pullback
of a representative along the literal Levi homeomorphism to the
identity-conjugated inducing object `WeylComparison.dynamicInducing`. The two
Levi homeomorphisms send each element to the same rational point, because
conjugation by `1` is trivial.

`componentDensity_eq_targetScalar` fixes an orbit representative `A` and a
compact Weyl lift `n` of the comparison data. It also takes a special compact
`L` that equals all the compacts in the data
(`SourceCompactCompatibility`) and opposite scalar data `P'` for the target
cocharacter at the comparison compact. These data are for the representation
obtained by conjugating the inducing object of `A` by `n` and changing the
cocharacter to the target one. The theorem shows that the inverse of the
canonical scalar of `P'` is regular on the unitary characters and that the
density at the class of `A` equals the Plancherel constant of the source
times the value of that inverse scalar at the trivial character.

The proof follows the one of `rationalSourceDensityTransport_of_commonLevi`.
`SourceForm.orbitDensity_representative` expresses the density through
the opposite scalar data of the pullback of `A` along the identity
conjugation. `rationalUnitaryValue_conjugate_change` transports that value
to `P'`. It uses IV.3(1) for admissible representations at a common compact
(`conditionalDynamicCommonLeviScalarAdmissible`) and the common-Levi
splitting of the special compact for the conjugated and target cocharacters
(`SourceConstants.isCommonLeviSplitting_of_conjugate_centralizer` with
`StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong`).

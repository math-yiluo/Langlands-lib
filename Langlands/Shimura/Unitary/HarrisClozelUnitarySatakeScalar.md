# The unitary spherical base-change scalar

`unitaryBaseChange_mapDomain` derives an equality of rational coset sums from the normalized Satake identity of a spherical base-change homomorphism. The Iwasawa exponent specifications determine the two exponent functions uniquely. Use the chart valuations for both, then group terms by their matrix exponents. By `mapDomain_linearSatake_apply` the same nonzero weight occurs on both sides for each exponent. Cancel this weight and use injectivity of `unitaryExponentHom` to recover an equality on unitary cocharacters.

`unitaryNormCharacter` composes a torus character with evaluation of cocharacters and the norm on the linear exponent lattice. `unitarySatakeCharacter_baseChange` evaluates the equality of grouped coefficients at this character. The scalar is the sum over linear cosets of the original rational Hecke coefficient times the character on the coset valuation. The character is unnormalized because the weights were canceled before evaluation.

`unitaryBaseChange_act` applies `unitarySatakeCharacter_act_subquotient` to obtain the same formula on level vectors of any subquotient of the principal series of an unramified character. These results concern a given spherical base change and use its Satake identity alone.

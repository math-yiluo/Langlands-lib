# Regular unitary twists on the actual dynamic Levi

The regularity condition in Waldspurger V.1.1 uses the normalizer of the actual inducing Levi subgroup. This module gives, for the centralizer of a defining cocharacter, a dense open locus of unitary parameters at which the twists of the inducing representation are normalizer regular and their normalized inductions are irreducible.

## Setting

The ambient group `G` is connected reductive over a nonarchimedean local field `F`, and `χ` is a cocharacter of `G`; its dynamic Levi is the centralizer of `χ`, and its unramified parameters are the unramified characters for the rational norm characters of the canonical representing scheme of that Levi (the parameter scheme). The data also fix a split component `a` of the parameter scheme and a nontrivial smooth complex representation `A` of the dynamic Levi.

## Statements

`isNormalizerRegular_twistObject_of_presentation` takes parabolic data for `χ` (a parabolic root presentation of the dynamic parabolic of `χ` with the split component `a`, realizing the dynamic Levi) and a unitary unramified character `z` of the dynamic Levi. If the twist of the presentation representation of `A` (the same representation read on the represented Levi) by the character corresponding to `z` is normalizer regular, then so is the twist of `A` by the unitary parameter of `z` on the dynamic Levi. The represented and dynamic Levi point groups are equal as subgroups of `G(F)`, and the published comparison of twisted representations identifies the two twists along that equality; this statement does not use that `A` is nontrivial.

`exists_denseOpenRegularTwists_presentation` takes a character `ω` of the centre of the dynamic Levi that is a central character of `A`. It gives a set `O` of unramified parameters that is open, dense, and dense after restriction to unitary parameters, such that for every unitary `z` whose parameter lies in `O`, the twist of the presentation representation at the canonical parabolic data of `χ` is normalizer regular. The proof applies `exists_denseOpenRegularTwists` to the presentation representation, whose central character is `ω` transported along the equality of the Levi point groups.

`exists_denseOpenRegularTwists_dynamic` states the same conclusion for the twist of `A` by the unitary parameter on the dynamic Levi, combining the two previous statements.

`exists_denseOpenRegularUnitaryInductions_dynamic` assumes, in addition, that `A` is irreducible and square integrable modulo a normal central subgroup `C` of the dynamic Levi for a Haar measure on the Borel quotient by `C`, where `C` is the actual split centre (the image of the rational points of a split component of the parameter scheme), and takes a second cocharacter `ψ` with the same centralizer as `χ`. It gives an open dense set `U` of unitary unramified characters of the dynamic Levi such that, for every `z` in `U`, the twist of `A` by the unitary parameter of `z` is normalizer regular and its normalized induction from the parabolic of `ψ` with this Levi is irreducible. The central character comes from square integrability, `U` is the preimage of the regular locus under the continuous unitary parameter map, and irreducibility follows from Waldspurger IV.2.2(i) in its dynamic form, since the twisting character is unitary.

Three private lemmas transport normalizer regularity, central characters and nontriviality along an equality of subgroups.

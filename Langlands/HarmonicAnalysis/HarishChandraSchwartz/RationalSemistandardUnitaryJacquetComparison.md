# The unitary Jacquet module on a literal semistandard Levi

`literalUnitaryJacquetPart` takes the sum of the generalized weight spaces
whose characters are unitary on the split component of a semistandard
Levi. The ambient action is the ordinary normalized Jacquet action of
the literal Levi subgroup.

`literalUnitaryJacquetPartEquiv` compares this action with the represented
unitary Jacquet module along a model of the same parabolic. The two
actions have the same normalized radical coinvariants. Passing along the
point isomorphism of the Levi transports the split-component map, and
selecting generalized weights commutes with the resulting pullback.
The represented selection by normalized real part zero agrees with the
condition that every character value has norm one.

`repLength_literalUnitaryJacquetPart_eq` gives equality of the two lengths.
Pullback through the Levi point isomorphism preserves length because the
isomorphism is surjective, and the representation equivalence then
identifies that length with the represented one.

The comparison uses the unitary Jacquet module of Waldspurger, III.3,
in the represented and literal rational-point models.
[La formule de Plancherel pour les groupes p-adiques](https://doi.org/10.1017/S1474748003000082)

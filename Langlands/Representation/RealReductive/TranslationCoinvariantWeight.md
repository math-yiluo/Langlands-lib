# Cartan weights of Borel coinvariants under tensoring

`IsCoinvariantWeight d Y ξ q` records the defining relations of the right ideal
`vermaIdeal H Y ξ` on a nonzero functional. The functional vanishes on the
images of the positive root spaces selected by `Y`. Precomposing with the action
of `h` in the Cartan multiplies it by `ξ h`. This convention uses the unnormalized
weight and agrees with the right ideal in `SplitCartanVerma`.

`IsCoinvariantWeight.exists_sub_weight` applies to a tensor product whose second
factor has a finite weight basis. Write the functional in components by fixing
the second input to each basis vector. Some component is nonzero by linearity.
Choose such an index `i` maximizing the real part of `η i Y`. Commuting the
action of `Y` past a positive root operator shows that acting on basis vector
`i` gives zero in every coordinate of weight at most that height. Higher
coordinates have zero component by maximality. Thus only the first term of
`tensorLieAction_tmul` contributes for positive roots. The same formula for
Cartan elements gives the weight `ξ - η i` of the nonzero component.

`pullback` transports the relations across a surjective Lie intertwiner.
`central` applies `mul_mem_of_mem_vermaIdeal` and `sub_vermaCharacter_mem`
to the right ideal annihilating the functional. For a split Cartan and real
regular `Y` this identifies the central action on the functional with
`vermaCharacter hC hY ξ`. If the module has a generalized central character,
`vermaCharacter_eq_of_generalized` evaluates the defining nilpotence relation
on a vector detected by the functional to prove equality of the two characters.

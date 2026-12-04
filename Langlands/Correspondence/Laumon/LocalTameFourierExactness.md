# Exactness and continuous models for arbitrary local Fourier systems

Laumon (1987), (2.4.2.2) and (2.5.1), pp. 163 and 165, gives
concentration and exactness of the local transforms; the Library states
them as `LocalFourierConcentrationStatement` and
`LocalFourierExactStatement` in `LocalFourierComparison`. The tame rank
argument uses exactness on short exact sequences of lisse sheaves and
continuous models for the stalk actions of every compatible system.

`tameLocalFourierStalkExactness_of_localFourierExact` sends the
short exact sequence across the adic sheaf equivalence and forms its
distinguished triangle in degree zero. Exactness for a compatible
system applies to this triangle. Independence of the stalk maps
transfers the injectivity, surjectivity and range–kernel identity
to the requested system. Independence is
`localFourierStalkMap_eq_of_systems` in `LocalFourierStalkCanonicity`.

`tameLocalFourierContinuousStalk_of_localFourierConcentration` uses
the continuous finite model supplied by concentration. Independence
of the action at the closed pair identifies the two actions on the
same stalk, so the model works for the requested system
(`localFourierStalkAction_eq_of_systems`).

`TameLocalFourierReductionStatement` is the implication from
`LocalFourierExactStatement`, `LocalFourierConcentrationStatement`,
`TameLisseLineAfterConstantExtensionStatement`,
`TameLocalFourierConstantExtensionStatement` and
`TameLocalFourierLineStatement` to `LocalFourierTameVanishingStatement`.
`tameLocalFourierReduction` proves it: the two adapters above supply the
first two hypotheses of `tameLocalFourierDevissage` in
`LocalTameFourierReduction`. The five hypotheses are not proved here.

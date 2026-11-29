# Jacquet descent for an auxiliary standard intertwiner

In the proof of Waldspurger's Proposition V.1.1, the factor at a Weyl index descends to
an ordinary normalized Jacquet module along the outer parabolic. The two signs of its
cocharacter give the ordinary and opposite orientations. See *La formule de Plancherel
pour les groupes p-adiques, d’après Harish-Chandra*, printed p. 289.

`cFactorStagedIntertwinerOfMap` applies the normalizer translation, a supplied intertwiner
between the auxiliary Levi-normalized inductions, and normalized induction in stages.
`cFactorJacquetHomOfMap` applies normalized first adjointness. The equation
`cFactorJacquetHomOfMap_mk` identifies its value on a Jacquet class, transported by the lower
inducing equivalence, with `cFactorOfMap` on the original vector. The proof unfolds normalized
first adjointness and the stages restriction at the identity. `cFactorOfMap_integral` specializes
this construction to the defining convergent `cFactor`.

`cFactorContinuedIntertwiner` takes the actual `ContinuedPair.operator` at a regular
parameter, using `factorParameterIso` for parameter transport and `factorConjugateTwistEquiv`
for conjugate twists. `cFactorContinuedJacquetHom` descends this particular map.

# The regular limit on an inducing representative

`tendsto_regularizedWeakIntertwiningFiber_of_regularGerm` computes the
density-free right limit in the identification following equation (10) of
Waldspurger, *La formule de Plancherel pour les groupes p-adiques*,
VI.4.1(ii), printed p. 313.

The lemma takes full-domain continuations of the forward operator and of
both operators in the dual round trip, with regularity at the conjugate
unit parameter or its inverse. Composition of normalized comparisons
identifies the section carried through the opposite parabolic with the
normalized target section. Applying
`tendsto_oppositeCoefficient_of_regularGerm` gives the compact coefficient
of this target comparison times the inverse-parameter dual round-trip scalar.

The representative Levi element used in the operator formula agrees with
the identity-conjugated element of the intrinsic target fiber by equality
of their underlying rational points.
`coefficientTensorMap_targetFiberEquiv_eval` therefore converts the compact
evaluation to the Levi coefficient of the normalized comparison at the two
identities. Multiplication by the inverse of the source gamma gives the
asserted limit.

`exists_regularizedWeakRepresentativeContinuations` states that the three
full-domain continuations exist (as `Nonempty` types) and that their three
domains are nonempty. It obtains the normalized
comparison from `exists_normalizedOppositeToTarget`. The pairs defining
that comparison and its inverse witness provide the seeds for the
three full-domain continuations. The square-integrability normalization
gives admissibility and the split center, and admissibility and
irreducibility pass to the smooth dual.
The three seed regions also prove the domains are nonempty.
`exists_regularizedWeakOpenConullChart` intersects the nonvanishing sets of
the three chosen denominators, with inversion on the dual branches.

`oppositeIndex_pointSubgroups` identifies the actual parabolic and radical
of the chosen opposite presentation by replacing its cocharacter with
the inverse of the target cocharacter at the level of subgroup functors.

`gammaReal_mul_cReal_sq` rewrites the constant `γ c²` using the definition
of `c` in Waldspurger I.1, printed p. 241. The real value of the rank-one
gamma product divided by `γ` is `c`, so the square of that product divided
by `γ` is `γ c²`.

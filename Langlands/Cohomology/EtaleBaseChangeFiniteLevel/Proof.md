# Finite-level descent of étale cohomology classes

`baseChangeCohomologyFiniteLevel` proves `BaseChangeCohomologyFiniteLevelStatement`
at its universes `u`, `wL` and `wR`. For a separable algebraic extension
`L / K`, a quasi-compact quasi-separated `f : X ⟶ Spec K`, a commutative
ring `R` and a sheaf `A` of `R`-modules on the small étale site of `X`,
every class of `H^d(X_L, π^* A)`
comes from `H^d(X_E, u_E^* A)` for some intermediate field `E` finite over
`K`. The map on cohomology uses pullback along `p_E : X_L ⟶ X_E` and the
canonical coefficient isomorphism `levelCoefficientIso f R E A`.

The proof applies `baseChangeCohomologyFiniteLevelReduction` to
`baseChangeSectionsFiniteLevel` and `baseChangeInjectiveAcyclic`.
The reduction uses the acyclicity theorem to compute cohomology on `X_L`
with the pullback of an injective resolution of `A`. It applies descent
of sections in the kernel of the outgoing differential to a cocycle
representing the given class. The finite-level projection `u_E` is étale,
so the resolution pulled back to `X_E` is injective and the descended
cocycle defines a cohomology class there. The resolution comparison
identifies its image with the given class under the specified pullback
with coefficients.

The statement specializes the surjectivity in SGA 4, Exposé VII,
Corollaire 5.8 (printed p. 362, PDF p. 364, registered source
`sga4-1972-tome2-verdier-v-original-scan`). The proof combines descent
in degree zero with positive-degree vanishing for the pulled-back
injectives, as described in `SectionsProof` and `InjectiveAcyclicProof`.

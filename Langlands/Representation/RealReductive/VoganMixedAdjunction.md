# Coinduction through the inverse image of a real parabolic

For a theta-stable parabolic `Q` and real parabolic `P` of its Levi,
`realAdjoint_of_mixed` proves that a right adjoint value for
`Q.mixedInclusion P` restricts to a right adjoint value for the real
parabolic inclusion with the same counit. The module universe is `max u v w`.
Conversely `mixedAdjoint_of_real` proves the inverse image adjunction in
any common module universe when the real parabolic counit also intertwines
the nilradical action.

The constructions `onNil` and `onMixedNil` record the operation of the
nilradical of `Q` on modules of the two parabolics. These operations satisfy
covariance for their respective restrictions by compatibility of the compact
action and the representation law. For the converse, lift a test map by
the real parabolic adjunction. The lift intertwines the nilradical since
its composite with the counit does, by `action_intertwines`. Intertwining
on the Levi and on the nilradical suffices by the decomposition of the
parabolic Lie algebra, and uniqueness already holds on the Levi.

For the forward direction first construct a simultaneous realization in
`exists_mixedAdjoint`. Coinduce the restricted coefficient in the Levi and
lift its nilradical operation by the tensor product adjunction. The lifted
operation respects brackets by `action_commutator`. Extend the Levi module
using this action and apply the converse. Finally, compare any given
realization with this one by lifting their counits in both directions.
The resulting left inverse by adjunction uniqueness allows transport of
the real parabolic universal property to the given realization.

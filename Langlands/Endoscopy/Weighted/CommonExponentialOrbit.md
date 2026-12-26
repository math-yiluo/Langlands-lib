# Lie transport and the Jordan factors of a common twist

This construction links the shifted class in `CommonRefinement` to the integral row in `IntegralTwistRow` for Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, (5)–(6).

For a shifted class with projection, choose a geometric transporter from the base covering vector to the projection of a shifted representative. The projection's right inverse property recovers the shifted representative. Equivariance of the Lie map for the covering morphism and the inclusion into the ambient group transports its noncentral term. The central summand is fixed under the covering action, by the transport hypothesis of the shifted class. This proves `Projection.exists_transporter` for the entire vector.

For a surviving twist, `torsionPoint` lifts the torsion part to the twisted Levi using the integral unit and the rational Levi coordinates. `unipotent` selects the very rational point of the integral Jordan row. By the row factorization, its action on the lift gives a point above the original class representative (`lift_unipotent`). The subgroup's geometric coordinate is ordinary extension of scalars by `coordinate`.

`Refined.initial` is the ambient Lie vector obtained by applying the twist inclusion to the shifted base point. Functoriality of the Lie map identifies the row vector with transport of its chosen representative along the same inclusion. Now `Refined.conjugate` uses the single transporter above to realize both the projected covering representative and the whole ambient row vector. This comparison is before exponentiation.

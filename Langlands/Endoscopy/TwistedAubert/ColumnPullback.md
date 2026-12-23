# Evaluation at the identity under pinned reversal

This is the reversal case of the support calculation in AGIKMS §4.3,
pp. 84–86. The proof uses actual induced sections at parameter zero.

`ZeroParameter.Related` expresses equivalence of two smooth blocks after
identifying their ranks. For equal shapes and a zero parameter,
`ZeroParameter.compare` uses the block equivalences, removing and reinserting
the determinant twists of exponent zero. On evaluation at one this map acts
by a tensor product of linear equivalences, and thus preserves and reflects
vanishing. `ZeroParameter.block` converts a duality with the pinned pullback
into an equivalence in the opposite direction of pullback, using that the
pinned group automorphism squares to the identity.

For a standard module with given column realization, `Columns.zeroChart`
identifies it with the induction at zero parameter without changing the value
at one. Suppose the shape equals its reverse and `Columns.PairedBy` holds for
reversal. The pinned pullback reindexes the values by a tensor equivalence
and changes the parameter to the negative of its reverse, still zero. The
preceding comparisons give `Columns.reversed_equiv` from the pullback to the
original realization. This equivalence preserves and reflects vanishing at one.

With the pairs ordered from the ends and at most one fixed column, the
permutation is reversal and the shape is symmetric. `Columns.kernel_of_reversal`
therefore supplies a kernel model. In positive rank the scalar comparison
transfers the vanishing criterion to the prescribed twisting operator, and
a fixed nonzero Whittaker functional makes this operator involutive.
`Columns.exchange_of_paired` applies the orbit calculation at every stable
cut to deduce support exchange on the Jacquet module. This result concerns
the support filtration. Identifying the representations on fixed subquotients
requires a further argument.

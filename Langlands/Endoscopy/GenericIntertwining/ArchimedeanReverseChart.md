# Exponential coordinates and Haar measure for the Weyl quotient

For a Weyl lift $w$ from $P$ to $Q$, `reverseChart` is a contracting
chart of the complementary subgroup in the radical of $Q$. The chart
is the homeomorphism `reverseExpHomeomorph` from the inversion space.
Composing it with the quotient projection gives the homeomorphism
`expDomain` onto the integration domain.

The construction combines `ArchimedeanReverseDilation` with the
criterion of `ArchimedeanContractingChart`. In the full nilradical,
the product of the two exponentials is smooth in the ambient algebra.
Taking its nilradical logarithm and applying a linear left inverse of
`reverseInclusion` gives smooth multiplication in the smaller space.
Equivariance under `reverseSplitAd` follows from conjugation of the
exponentials. The negative regular direction supplies contraction.

Thus each additive Haar measure on the inversion space pushes forward
to a Haar measure on the complement. By `map_expDomain` its image on
the domain agrees with `quotientHaar` of this measure. In particular,
`measureLaw_quotientHaar` in `ArchimedeanQuotientJacobian` gives both
right invariance and the Levi change of variables. The image is nonzero,
sigma finite and finite on compact sets. These conclusions allow any
choice of the initial additive Haar scale.

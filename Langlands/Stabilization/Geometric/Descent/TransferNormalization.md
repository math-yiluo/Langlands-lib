# A common relative transfer factor and its two normalizations

The calculation comes from Arthur, *A stable trace formula II. Global descent
formulas*, §5, pp. 59–65 and 67–71, especially the normalization on p. 62
and (5.3), (5.5). It concerns the scalar in the comparison, conditional on
the cochains and lifts. The character convention is made explicit.

For the kernel torus $R$, fixed dual point $\kappa$ and base cochain $b$,
write $d_b=\operatorname{tate}_R(\mu_b)([\kappa])$. `BaseCochain.normalize`
sends a relative value $r$ to $r d_b^{-1}$. This also accommodates a factor
common to the two base constants by absorbing its inverse in $r$.
Multiplicativity and cancellation in $\mathbb C^\times$ give
$$r d_c^{-1}=\operatorname{tate}_R(\mu_b\mu_c^{-1})([\kappa])\, r d_b^{-1}.$$
No division by $r$ occurs.

`PhasePresentation.Comparison` gives the two base cochains and their
realizations with the change of conjugating element in `TransferBaseChange`,
now for the very same torus lift as in `PhasePresentation`. By the quotient
calculation the multiplier is `P.value`. Here the lift uses $k^{-1}\sigma(k)$
so its class is oriented as $\mu_b\mu_c^{-1}$, the inverse of the class
called $\nu_c$ on p. 64. The inverse pairing theorem of `TransferPhase`
identifies this multiplier with the inverse of the character value for
`A.data`, where `A` is a Hasse family satisfying adjunction with the given
choices of connecting maps.

`HasseData.inverted` inverts the three characters on the ambient group,
the centralizer and the quotient torus together. This preserves the neutral
characters and the two naturality identities by evaluating at the negatives
of the dual classes. Thus `normalized_eq_phase` gives the changed scalar as
the original scalar multiplied by the phase of the rational class in this
inverted convention. The character orthogonality argument for `HasseData`
applies to this convention as well.

The result does not identify either sign convention with a separately
specified canonical duality. To apply it to absolute transfer factors one
must supply the torus presentations, the adjunction input and a common
relative value with these two normalizations. Existence of the presentations
and invariance of relative transfer under transport are outside the calculation.

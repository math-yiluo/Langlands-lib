# Endoscopic projection and inheritance of coefficient comparison

`EndoscopicRestrictionLaws` gives the deduction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.1.4(i) and the
nonmaximal step of (ii), pp. 318–320. It concerns the endoscopic sum of
II.3.8 in two rows with `EndoscopicRestriction` data.

For each contributing pair the sets of primed classes above $J$ coincide.
The matrix weight at this pair times its restriction factor equals the
matrix weight at the projected pair divided by $[Z_J:Z]$.

For a stable input $\delta$ satisfying the primed `StableComparison`, the
restriction comparison persists after transfer and pullback, with the same
factor. Summing gives
$$\rho^{G,\mathcal E}_J(\delta)=
    \pi\bigl(\rho^{G_J,\mathcal E}_J(\delta)\bigr),$$
where $\pi$ denotes the projection `map`. With `SameWeights`, equality
with the ordinary coefficient of the transferred input for $G_J$ implies
the corresponding equality for $G$.

All conclusions concern the given pair of sums in fixed auxiliary
coordinates. They assume the projection on contributing pairs, the
root and center data and the transfer squares built into the rows. For a
nonmaximal class one needs the comparison on the smaller group to apply
the last implication. The maximal comparison and the identity of weighted
integrals require the subsequent separation argument.

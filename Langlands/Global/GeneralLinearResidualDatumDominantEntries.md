# Evaluating the first jumps on the raised charts

`IsDominantNumerator g L G` records a common choice of cleared numerators
$G_i$ witnessing `HasDominantBounds g L`. The lemma `hasDominantBounds_iff`
identifies the latter with existence of such a choice. This makes the same
numerator available for all the first residues of a coefficient.

Fix an isolated wall $(j,h)$ at the strictly decreasing real part $z$.
On any chart plane with that real part, the quotients $G_i/Q_{jh}$ of
`dominantResidue` are continuous and polynomially bounded in the imaginary
coordinates. Indeed, `IsDominantWall.cofactor_bound` bounds the denominator
away from zero. For the numerator take the estimate with $R=\|z\|$ and use
`one_add_norm_planeParameter_le` to compare the two norms.
On a rank-compatible chart `integrable_weightedPlaneKernel` then gives
integrability after reinserting the Laplace factors of the smooth compactly
supported profile. This proves `dominantEntry_eq_sum` by
`groupedPlanePairing_eq_sum`, expressing the grouped entry of these quotients
as a finite sum of individual Weyl terms.

When the plane also satisfies $s_j-s_h=1$, `IsDominantWall.tendsto_residue`
identifies every transverse residue with its quotient pointwise.
`IsDominantNumerator.joinedBlockEntry_eq` substitutes those equalities in the
grouped integral. Both initial intervals have length one, so the jump equals
$2\pi\sqrt{1/2}$ times `dominantEntry` on the given plane. In particular
`dominantWall_of_crossingChart` supplies the geometric hypotheses for the
raised charts of an ordered singleton path. No movement of the joined
interval toward the imaginary plane enters these identities.

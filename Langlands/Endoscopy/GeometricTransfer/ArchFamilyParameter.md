# Invariant parameters for orbital families

For the orbital family of a disjoint union of components in a common Haar
coordinate, `ArchOrbital.Family.cutoffs` combines the cutoff criteria at
an arbitrary support set $S$. The support set on a component is the
preimage of $S$. The regular filter `Family.indices` prescribes a separate
neighborhood in each component, as in `Family.rows_near`.

A test supported away from $S$ restricts to such a test on each component,
so the vanishing condition holds for this filter. For the multiplication
condition, take the preimage of the prescribed regular neighborhood in each
component and use the component cutoffs. The resulting multipliers on
points are one near each point of $S$ because the component inclusions are
open embeddings. Both identities for multiplication hold componentwise.

Suppose the regular parameter maps $r_i$ take values in a common space.
`Family.parameter` sends $(i,j)$ to $r_i(j)$. For a finite family,
`indices_comap` identifies the pullback of any parameter filter with the
combined filter of its component pullbacks. The proof takes a finite
intersection in the parameter space. `smoothParameter` then applies the
cutoff criterion and realizes each smooth parameter multiplier via the
product equivalence on orbital quotients.

This extends the cutoff step of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.2, pp. 121–124, to the disjoint
union model. The smooth parameter hypotheses are required on each component.

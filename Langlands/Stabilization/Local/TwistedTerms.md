# The two terms for localization at a splitting field

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5, p. 1235, use the complex in the display between $(*)$
and (1). With `D` the based root datum of $M$ and $\theta$ the pinned
automorphism, `TwistedTerms.terms` constructs

$$
  \widehat T/\widehat T^{\widehat\theta,0}
  \xrightarrow{1-\widehat\theta} \widehat T/Z(\widehat M).
$$

Here `First` and `Second` are the quotient groups, and the differential
sends the class of $t$ to the class of $t/\widehat\theta(t)$.
`DualTwist.reduced` first forms this ratio in $\widehat T$. Passing to
`Second` then gives the differential. Keeping the two steps separate
allows one to compare ratios before dividing by the centre.

The action $\sigma$ of a group $\Gamma$ on the root datum may move
the base. It is required to commute with $\theta$. For the application
$\Gamma$ is the Galois group of the chosen splitting extension acting
in coordinates for the chosen torus. `dualAction` acts on characters
by precomposition with the inverse lattice action. This action preserves
the centre, and commutation implies `difference_action`. It preserves
the fixed subgroup and, by continuity, its identity component.
`quotientAction` therefore gives the two actions and the differential
is equivariant. These are the data required by `WeilLocalization.Terms`.

The scoped topology on the dual torus is pointwise convergence on the
cocharacter lattice. Injectivity of evaluation gives Hausdorffness.
`neutral_eq` identifies the topology used in `dualNeutral` with the
subspace topology by composition of the inducing maps. The fixed set is
closed as an equalizer, so its closed identity component is closed in
the torus. Consequently the first quotient is a Hausdorff topological
group, as needed for continuous descent to idèle classes.

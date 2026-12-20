# Prescribing finitely many stable orbital sums

This is a local interpolation argument in the auxiliary space of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
I.2.1, pp. 27–28, and I.2.4, pp. 34–35. The sums and normalized
individual integrals use the measures of [Stable](Stable.md). Work
in characteristic zero with convergent integrals.

`Stable.Isolated R p` concerns a finite set $R$ of regular lifts. If a
downstairs rational conjugation takes the projection of some $q\in R$
to that of $p$, then $q=p$ and that conjugation fixes the lift $p$.
For a finite family of stable class labels $d_i$, `Stable.Separated`
requires a choice $p_i$ in each given rational transversal with nonzero
projected discriminant. The isolation condition must hold against all
members of all the transversals, with a projected match forcing equality
of the labels as well. These hypotheses explicitly exclude collisions
after projection, including those caused by central translation.

`Stable.peak` gives a test supported over a prescribed open neighborhood
of the projection of an isolated $p\in R$, with nonzero normalized
integral at $p$ and zero integrals on the other members of $R$. Begin
with a [test of value one](CentralBump.md) at $p$. In each neutral
centralizer quotient exclude the whole quotient for $q\ne p$, and
for $q=p$ exclude the closed set where the test along the orbit has
nonpositive real part. The projected orbit is proper by
[semisimple orbit properness](SemisimpleOrbitProper.md), so these sets
have closed images. Isolation keeps the projection of $p$ outside them
all. Choose another test of value one supported over the resulting open
neighborhood. `Stable.trim` retains the first test precisely on the
nonzero locus of the second. That locus is centrally invariant, so the
inverse character law is unchanged. On the chosen orbit the real part
is nonnegative and is one at the identity coset. Continuity, convergence
and positive measure of nonempty open sets on the quotient give a
strictly positive real integral before discriminant normalization.

`Stable.interpolate` applies this construction on the union of the
transversals. In each test only one summand in one stable sum survives.
Scale by the prescribed value divided by that nonzero summand and add
the tests. This prescribes every stable sum simultaneously and keeps
the projected support inside any given open set containing the projections
of the chosen representatives.

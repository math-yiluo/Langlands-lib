# Localizing a geometric transfer lift

`Twisted.twistedLift` proves [TwistedLiftStatement](TwistedLift.md).
It starts from the surjectivity in `LeviTransfers.image` and the cutoff
compatibility in `LeviParameters`. This localizes a given system of
transfers in fixed measure coordinates, in the spirit of the clopen
cutoffs and dual transfer in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.8, pp. 136–137. The support
control is used in the exterior comparison of vol. 2, VIII.4.4(4)–(5),
pp. 976–977.

## A single cutoff for every component

Fix a finite set of labels $S$ and a geometric source distribution
$\delta$ supported over $S$. Choose a preimage $d$ by `LeviTransfers.image`.
For each component $d_i$, geometricity gives a support covered by finitely
many rational orbits downstairs. The label is constant on each orbit.
Thus `geom_has_finite_support` gives a finite set $R_i$ of labels supporting
$d_i$ through the auxiliary projection. Set $R=\bigcup_i R_i$, still finite.
No finiteness of the set of orbits in a whole fibre is needed.

For each $s\in S$, choose a clopen neighbourhood inside the open complement
of $R\setminus S$. Their finite union $U$ is clopen, contains $S$ and
satisfies $U\cap R\subseteq S$. This also works for $S=\varnothing$.

## Transposing the projection

Write $P_i$ for multiplication of tests by the pulled-back indicator of
$U$ on component $i$, and $P$ for the corresponding source cutoff. Put
$e_i=P_i^*d_i$. Multiplication preserves vanishing on the original support,
so each $e_i$ is still geometric. A test vanishing over $S$ vanishes after
cutting over all of $R_i$, hence $e_i$ is supported over $S$.

With $t_i$ the test transfers, `weightedFamilySum_apply` and commutation
with cutoffs give

$$
 E.\mathrm{transfer}(e)=\sum_i t_i^* P_i^* d_i
 = P^* E.\mathrm{transfer}(d)=P^*\delta=\delta.
$$

Indeed, the difference between a test and its cutoff vanishes over $S$.
Finally `sourceStabilityLaws` makes a common regular evaluation geometric.
By `ClopenTests.supported_eq_sum`, support over its singleton label is a
local annihilator condition. Every neighbourhood of this label contains
the label of the point itself, so the evaluation kills every class
vanishing there locally. Applying the finite-set construction gives the
asserted regular lift.

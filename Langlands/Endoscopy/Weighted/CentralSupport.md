# Uniform support of the auxiliary central integral

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.4.2, pp. 301–302, the support property (2) gives compact
support in the integral against the inverse unramified character. See
also II.4.3, pp. 303–304 for its use with induced elliptic data.
`CentralSupportStatement` formulates a sufficient condition for uniformity
as the semisimple class varies. This is a derived criterion for the
comparisons in II.4.5 and II.4.7–8, pp. 304–309.

## Height and translation

Write $C$ for the space of classes, $q$ for its regular parameter map
and $D.C$ for the auxiliary central group. `AuxiliaryHeight D q` gives
an action by central elements, taking the chosen compact open subgroup
of $D.C$ into the ambient compact open subgroup. A continuous height $h$
on the ambient twisted space takes values in a topological abelian group
$Z$. Translation by $z$ multiplies the height by $v(z)$, where $v$ is a
homomorphism with compact inverse images of compact sets. A continuous
map $y:C\to Z$ specifies the height of the unshifted lift.

Two conditions are imposed on the ordinary weighted integral at its
specified Haar measure for each distribution in the local dual over $c$.
On compact open and closed sets disjoint from the height fiber $y(c)$,
the integral of the indicator against the lift vanishes. For the central
translate, the integral is given by pulling the indicator back along the
central action. This formulation only uses compact clopen tests. It
requires a compatible choice of lifts on class fibers.

`HeightControlStatement` gives the consequence for the hyperspecial
coset $\widetilde K$. A nonzero contribution implies
$v(z)y(c)\in h(\widetilde K)$. The value is constant on the indicated
central coset of $z$, since integral central elements preserve
$\widetilde K$. The inverse character in the average is also constant
there by `Auxiliary.unramified`.

## Common representatives

`UniformCellsStatement` asks for an open neighborhood $U$ of any compact
set of classes and one finite family of disjoint central cosets resolving
every distribution in the sum of the local duals over $U$. The key bound,
for $U$ contained in a compact neighborhood $W$, is
$$
 z\in v^{-1}\bigl(h(\widetilde K)y(W)^{-1}\bigr).
$$
This compact set admits a finite cover by integral central cosets. All
conditions defining `Auxiliary.Resolves` for a fixed family are linear.

`ShiftedCellsStatement` specializes the result to a geometric distribution
and its nearby translates. The index translations must respect continuous
class maps tending pointwise to the identity along the specified filter.
Only finitely many classes enter the distribution, so those classes and
their translates eventually lie in a single such $U$.

These statements do not construct the height or establish the two
weighted integral hypotheses for a particular group.

# Induction on an intermediate fixed center

`InvariantCut.CenterInduction.family` constructs the induced family of
`UnitSpecialization` on the split torus of a Levi $L$ above an invariant cut
$M$. The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–196 and II.1.7 (9)–(11), pp. 202–203,
with the use of descent in II.4.1 (1), p. 301. The construction combines the
integral coordinates of `FixedRootRestriction` with a separation condition
motivated by I.6.1, p. 157 and II.4.6, pp. 306–307. The realization as a
family in `DeformationGerms` is internal and conditional.

## The torus and the distribution

Fix the action on a based datum, real Euclidean coordinates, integral bases
$b,c$ of the restricted character lattices at $M,L$, and an ordinary row $P$
at $M$. Assume that the ambient relative roots form a root set. Write $t$ for
`torusMap` of the integral restriction matrix in those bases. The character
list on the second torus is the list constructed at the cut $L$. Each
component of $t$ is a product of integral powers, hence continuous.

Assume `LeviSeparationStatement`, residue characteristic $p>5$, and
`ExponentialBound` with dimension parameter at least the number of absolute
roots. At every cut the ambient relative root set is an image of the absolute
roots, so its cardinality is less than $p$ by `ExponentialBound.dim_add_one_lt`.
Thus `separates` supplies separation of constants for this list.

For a distribution $\gamma$ on $M$, `CenterInduction` supplies translations
$\tau_a$ at $L$ and maps $j_R$ for $L\le R$, with

$$
  i_L(\operatorname{shift}_{t(a)}\gamma)=\tau_a(i_L\gamma),\qquad
  j_R\circ i_L=i_R,
$$

where $i_R$ denotes induction from $M$. It also supplies a finite expansion
$i_L\gamma=\sum_i s_i\eta_i$. The two identities give the transit equation
for `family` by composition. `up` extends the maps $j_R$ by zero outside
$L\le R$, where the transit equation imposes no condition.

## Induced deformation

For fixed $H$ and target scalars on the second character lattice,
`restrictedRoots` indexes the basis sum at $R$ by the distinct restrictions
of the indices of the first row in $R$. Given `TwistedRootRestrictionStatement`
and the centralizer root data for $L\le R\le H$, `inducedOrbits` constructs
`RestrictedBases` by `Images.restricted`. `partner_characters` yields the
required evaluation identity on every contributing partner.

Three geometric and analytic hypotheses enter `inducedOrbits` separately.
The shifted pairs must lie in the span of the parabolic orbit rows in general
position at the first center. At the second center the families must admit
the stated local slices. For each $\eta_i$ the simultaneous family of
integrals indexed by $L\le R\le H$ must lie in the span of `unitTerms`, with
unshifted value the general-position limit of their weighted sum. Under these
hypotheses the constructed data satisfy `FlatData.InducedOrbits`.

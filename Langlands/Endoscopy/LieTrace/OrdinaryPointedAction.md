# A pointed action from simultaneous star actions

Let $S$ be the quasi-split ambient group and $H$ its endoscopic group.
`SimultaneousStars` expresses a condition on a pair of actions of a group
$\Gamma$. For each element of $\Gamma$, a single Galois element must
induce both actions, on the based ambient datum and on the endoscopic
root datum. The condition allows a finite joint image without choosing a
homomorphic section of the quotient map.

`HasPinnedDualGroups.exists_pointed` takes these actions, the pinned
complex dual realizations, and an adjusted point $\kappa$. For discrete
$\Gamma$ it constructs a `Langlands.Ngo.PointedDatum` with that point
and the given ambient action. Its `parameterAction` intertwines the
cocharacter lattices under $\ell$ with the specified endoscopic action.
The construction uses the definitions of the stabilizer and its
base-preserving subgroup in `Langlands.Ngo.Endoscopy.Stabilizer`.

## Proof

1. The compatibility of the two dual tori carries every positive
   endoscopic coroot to a positive ambient coroot. Since it also
   commutes with negation, an identified pair of coroots has the same
   sign. An ambient lift on the cocharacter lattice transports coroot
   correspondences to coroot correspondences. Its action therefore
   preserves positivity on the subsystem when the endoscopic action is
   based. Here `isPos_flip_iff` identifies the signs on roots and coroots.
2. For each Galois element take the ambient Weyl correction from
   `OrdinaryDualStar`. The resulting element of the extended Weyl group
   fixes the adjusted point. Its coroot subsystem is the given endoscopic
   subsystem by `IsAdjustedPoint.subsystem`. The positivity calculation
   and `mem_kappaPi0_iff` place the lift in the subgroup preserving the
   induced base supplied by `kappaBase`.
3. An element of this subgroup is determined by its ambient based
   projection and its full action. Indeed cancellation recovers its Weyl
   coordinate. The full action is itself determined by the endoscopic
   action because $\ell$ is bijective. These uniqueness statements and
   compatibility of `LiftsStar` with products give the identity and
   multiplication laws for the chosen lifts. Discreteness gives local
   constancy. This works for nonelliptic data as well.

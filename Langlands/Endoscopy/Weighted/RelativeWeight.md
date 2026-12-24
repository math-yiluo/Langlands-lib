# Descent with independent ambient and centralizer heights

This is a pointwise version of the separation used in Arthur, *The local
behaviour of weighted orbital integrals*, §6, (6.1)–(6.2), pp. 250–252,
for the modified heights in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, II.1.5, pp. 194–195. The result is
derived from [face descent](FaceDescent.md) by [projecting the centralizer
heights](ProjectedChambers.md). It leaves the two height systems independent,
as needed when the two maximal compact subgroups are chosen separately.
This module states the result without proof. No group realization or
integration is asserted.

Write $R',b$ for the ambient roots and twisted Levi space, $R,a$ for the
centralizer roots and Levi space. For each face $Q$, `chamberAbove` chooses
a chamber $P$ whose positive roots contain $Q$. The first clause of
`RelativeWeightStatement` guarantees this for any root set and subspace.
For a pair $Q,V$ of ambient and centralizer faces use the two chosen
chambers $P,S$ and project to the space of $Q$. Then `relativeChange` is

$$
  k_{Q,V}=\operatorname{pr}_{\mathfrak a_Q}(K_P-H_S),
$$

and `relativeWeight` is the product of the centralizer `retainedWeight`
at $V$ with $f_Q(k_{Q,V})$. Only indices whose roots survive in the Levi
of $V$ enter the retained weight.

* `RelativeExpansionStatement` assumes $b\subseteq a$, the root and Levi
  space hypotheses and refinement of the restricted centralizer walls by
  the ambient arrangement. One system of `SeparateHeights` functions works
  for all `FaceSections` $D$, all $K,H$ whose negatives are positive
  orthogonal sets, and all finite modifications satisfying `ProjectsRoots`.
  The weight for $K$ with roots $\beta$ and parameters $ct$ is the sum
  over $Q$ and $L\in D.\mathrm{support}(Q)$ of the descent coefficient
  times `relativeWeight` with roots $\alpha$, parameters $t$ and
  $V=D.\mathrm{selected}(Q,L)$. Indeed the projected system $T$ of
  `ProjectedChambersStatement` gives the same projected value as $H_S$
  because $V$ contains the positive set of $D.x(Q)$ in $R$. The change
  $K-T$ is signed. Its value on $Q$ is therefore independent of either
  choice of chamber and gives the change in `DescendModificationStatement`.
* `RelativeTranslationStatement` shifts $H$ on all its chambers by $d\in a$
  and $K$ on its chambers by $\operatorname{pr}_b d$. The shifts cancel
  on projecting to $\mathfrak a_Q\subseteq b$. The retained weight is
  unchanged by `RetainedTranslationStatement` when both centralizer height
  systems have positive orthogonal negatives. This clause imposes no
  positivity condition on the ambient heights.
* `RelativeRestrictionStatement` permits replacing $H$ by $H_0$ if the two
  agree on every chamber above $V$. Indeed the modified height used at a
  Levi chamber $S_0$ only reads the value at $V\cup S_0$, a chamber above
  $V$. This gives equality of the family sums even before taking the limit.
  The chosen chamber for `relativeChange` also lies above $V$.

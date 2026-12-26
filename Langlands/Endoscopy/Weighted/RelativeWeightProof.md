# Descent with independent ambient and centralizer heights: proof

The module `Langlands.Endoscopy.Weighted.RelativeWeightProof` proves
`RelativeWeightStatement` of `Langlands.Endoscopy.Weighted.RelativeWeight`, the
pointwise separation behind Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.5, pp. 194–195, and Arthur, *The local
behaviour of weighted orbital integrals*, §6, (6.1)–(6.2), pp. 250–252; see
`RelativeWeight.md` for the conventions and sources. Each of the four clauses
of the statement is a separate theorem in the namespace
`Langlands.Endoscopy.Weighted.ChamberWeight.RelativeWeight`, and the final
theorem `relativeWeightDescent` assembles them.

The proof uses four results:

* `projectedChambers` (module `ProjectedChambersProof`), which proves
  `ProjectedChambersStatement`;
* `faceDescent` (module `FaceDescentProof`), which proves
  `FaceDescentStatement`, the conjunction of `FaceSectionsStatement` and
  `DescendModificationStatement`;
* `faceExpansion` (module `FaceExpansionProof`), which proves
  `FaceExpansionStatement`, the conjunction of `FaceValuesStatement` and the
  existence of `SeparateHeights` functions;
* `Unramified.retainedTranslation` (module `InnerOrbitProof`), which proves
  `RetainedTranslationStatement`.

Notation: $R',b$ are the ambient roots and twisted Levi space, $R,a$ the
centralizer roots and Levi space. For a face $Q$ of $R'$ in $b$ write $b_Q$
for `faceSpace R' b Q` and $\operatorname{pr}_{b_Q}$ for its orthogonal
projection (`starProjection`). For faces $Q$ of $R'$ in $b$ and $V$ of $R$ in
$a$ put $P_Q=$ `chamberAbove R' b Q` and $S_V=$ `chamberAbove R a V`, so that
`relativeChange` is $\operatorname{pr}_{b_Q}(K(P_Q)-H(S_V))$.

## Choice of chambers

`chamberAbove_spec`: if $R$ is a root set and $Q$ a face of $R$ in $a$, then
`chamberAbove R a Q` is a chamber of $R$ in $a$ containing $Q$. By definition
of `faces`, $Q=\operatorname{posSet}(R,x)$ for some $x\in a$, and
`exists_parabolic_posSet_subset` gives a chamber containing this positive set.
So the predicate chosen by `Classical.epsilon` in `chamberAbove` is
satisfiable, and `Classical.epsilon_spec` gives the claim. This is the first
clause of `RelativeWeightStatement`.

## Expansion

`relativeExpansion_of` derives `RelativeExpansionStatement` from
`ProjectedChambersStatement`, `FaceDescentStatement` and
`FaceExpansionStatement`. Fix $R',R,b,a$ with the hypotheses of the statement,
including $b\subseteq a$ and the alignment of restricted roots.

1. *One system of separating functions.* The second clause of
   `FaceExpansionStatement` for $R',b$ gives functions $f$ with
   `SeparateHeights R' b f`. They are chosen before the face sections $D$, the
   heights $K,H$ and the modification $(\beta,\alpha,c,t)$, and are the
   functions of the conclusion.
2. *Projected heights.* Given $D$, $K$ and $H$ with $-K$ and $-H$ positive
   orthogonal sets, `ProjectedChambersStatement` applied to $H$ gives a
   $b$-valued system $T$ with $-T$ a positive orthogonal set for $R'$,
   `HeightsUnder R' R b a T H`, and, for every face $Q$, every chamber $P$
   of $R'$ above $Q$ and every chamber $S$ of $R$ containing
   $\operatorname{posSet}(R,D.x(Q))$,
   $\operatorname{pr}_{b_Q}T(P)=\operatorname{pr}_{b_Q}H(S)$.
3. *Face values of the change.* Since $-K$ and $-T$ are positive orthogonal
   sets, $K$ and $T$ witness `SignedHeight R' b (K - T)`.
   `FaceValuesStatement` gives values $k$ with
   `ProjectsOnFaces R' b (K - T) k`: $k_Q=\operatorname{pr}_{b_Q}(K(P)-T(P))$
   for every chamber $P$ above $Q$.
4. *Descent.* `DescendModificationStatement`, applied with the changed height
   $K$, the reference height $H'=T$ and the centralizer height $H$, writes
   $\mathrm{twistedWeight}(R',b,\mathrm{modified}(b,K,\beta,ct))$ as
   $$
   \sum_{Q}f_Q(k_Q)\sum_{L\in D.\mathrm{support}(Q)}d(b,z_Q,a,L)\,
   \mathrm{retainedWeight}(R,a,H,\alpha,t,V_{Q,L}),
   $$
   with $z_Q=\operatorname{centralSpace}(\operatorname{leviRoots}(R',Q))$ and
   $V_{Q,L}=D.\mathrm{selected}(Q,L)$.
5. *Identification of the face values.* For $Q$ a face and $L$ in the support,
   `FaceSectionsStatement` shows that $V=V_{Q,L}$ is a face of $R$ in $a$. By
   the choice of chambers, $P_Q$ is a chamber above $Q$ and $S_V$ a chamber
   containing $V$. By definition of `FaceSections.selected`, $V$ contains
   $\operatorname{posSet}(R,D.x(Q))$, hence so does $S_V$. Steps 3 and 2 at
   $P=P_Q$ and $S=S_V$ give
   $$
   k_Q=\operatorname{pr}_{b_Q}K(P_Q)-\operatorname{pr}_{b_Q}T(P_Q)
      =\operatorname{pr}_{b_Q}K(P_Q)-\operatorname{pr}_{b_Q}H(S_V),
   $$
   which is `relativeChange R' R b a K H Q V`.
6. Distributing $f_Q(k_Q)$ over the inner sum and reordering the three factors
   turns each term into the descent coefficient times
   `relativeWeight R' R b a K H α t Q V (f Q)`.

## Translation

`relativeTranslation_of` derives `RelativeTranslationStatement` from
`RetainedTranslationStatement`. Suppose $H'(S)=d+H(S)$ on the chambers of $R$
in $a$ and $K'(P)=\operatorname{pr}_b d+K(P)$ on the chambers of $R'$ in $b$,
for some $d\in a$. Since $b_Q\subseteq b$ (`faceSpace_le`),
$\operatorname{pr}_{b_Q}\circ\operatorname{pr}_b=\operatorname{pr}_{b_Q}$
(`Submodule.starProjection_comp_starProjection_of_le`). The chosen chambers
$P_Q$ and $S_V$ are chambers by the choice of chambers, so the hypotheses
apply to them, and linearity of $\operatorname{pr}_{b_Q}$ gives
$$
\operatorname{pr}_{b_Q}\bigl((\operatorname{pr}_b d+K(P_Q))-(d+H(S_V))\bigr)
=\operatorname{pr}_{b_Q}K(P_Q)-\operatorname{pr}_{b_Q}H(S_V):
$$
the relative change is unchanged. The retained weight at $V$ is unchanged by
`RetainedTranslationStatement`, which applies because $R$ is a root set, $a$ a
Levi space, $V$ a face and $-H,-H'$ positive orthogonal sets. No hypothesis on
$K$ or $K'$ beyond the translation identity is used.

## Restriction

`relativeRestriction` proves `RelativeRestrictionStatement`. Suppose $H$ and
$H_0$ agree on every chamber of $R$ in $a$ containing the face $V$.

* The retained weights at $V$ agree. By definition, `retainedWeight R a H α t V`
  is `twistedWeight` for $\operatorname{leviRoots}(R,V)$ of the heights
  $S\mapsto\mathrm{modified}(a,S'\mapsto H(V\cup S'),\ldots)(S)$, that is, the
  limit at $0$ of `cM` of the associated `heightFamily`. The sum `cM` runs over
  the chambers $S$ of $\operatorname{leviRoots}(R,V)$ in $a$. For each such $S$,
  `union_mem_parabolics` shows that $V\cup S$ is a chamber of $R$ in $a$, and
  it contains $V$. So $H(V\cup S)=H_0(V\cup S)$. The term of `cM` at $S$ reads
  the height only through `modified` at $S$, which subtracts from $H(V\cup S)$
  a correction depending only on $S$ and the retained roots. Hence the two sums
  agree term by term for every spectral parameter, and so do their limits.
* The relative changes agree, since the chosen chamber $S_V$ contains $V$ by
  the choice of chambers, so $H(S_V)=H_0(S_V)$.

Only $R$ being a root set and $V$ being a face are used; $Q$ is arbitrary.

## Assembly

`relativeWeightDescent : RelativeWeightStatement` is the conjunction of
`chamberAbove_spec`, `relativeExpansion_of projectedChambers faceDescent
faceExpansion`, `relativeTranslation_of retainedTranslation` and
`relativeRestriction`. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

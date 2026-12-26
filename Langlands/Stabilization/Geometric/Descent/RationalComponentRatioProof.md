# Proof of the rational component ratio

The module `Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof` proves
`RationalComponentRatioStatement` (module
[`RationalComponentRatio`](RationalComponentRatio.md)) as the theorem
`rationalComponentRatio`. The statement and its source are described on that page. The
proof is the theorem `RationalComponentRatio.rationalComponentRatio_explicit`, which states
the same conjunction with the `let` bindings of the statement written out.

Notation: $F$ is a field of characteristic zero, $q:G\to Q$ is a `CentralQuotient` for the
closed central induced torus $i:Z\to G$, $x\in G(F)$, $y=q(x)$, $C$ and $D$ are the full
centralizers `fullCentralizer` of $x$ and $y$, $C^\circ$ and $D^\circ$ are their identity
components, with inclusions `neutralι`, and $E=q^{-1}(D^\circ)$ is `descendant`, with
inclusion `descendantι`. Write $A=C(F)/C^\circ(F)$ and $B=D(F)/D^\circ(F)$, and
$f:A\to B$ for `rationalComponentMap` of `fullCentralizerMap`.

## The neutral preimage

1. *$C^\circ\subseteq E$* (`range_neutralι_le_descendantι`). The restriction of $q$ to the
   centralizers induces a map of identity components (`IdentityComponent.map`), and
   `map_comp_neutralι` records that it is compatible with `neutralι`. So the points of
   $C^\circ$ map into $D^\circ$ (`range_descendantι`).
2. *$E$ is connected* (`connectedSpace_descendant`). An induced torus is a torus
   (`IsInducedTorus.isTorus`), hence smooth (`IsTorus.smooth`) and geometrically connected
   (`IsTorus.isRelativeTorus` and `RelativeTorus.IsTorus.geometricallyConnected`). The
   homomorphism $q$ is quasi-compact, since $G$ and $Q$ are affine. It is smooth by
   `IsFppfQuotient.smooth_of_smooth_kernel`, because its kernel is represented by the smooth
   $Z$. It is surjective as an fppf quotient. Its actual kernel is identified with $Z$, so it
   is geometrically connected (`KernelRepresentative.geometricallyConnected`). Since
   $D^\circ$ is connected, `SubgroupPreimage.connectedSpace_of_geometricallyConnected_kernel`
   shows that $E$ is connected.
3. *$E\subseteq C^\circ$* (`range_descendantι_le_neutralι`). Let $e$ be the inclusion of
   $E$ in $G$, regarded as a point of $G$ over $E$, and $x_E$ the constant point $x$ over
   $E$. The image $q(e)$ factors through $D^\circ\subseteq D$, so it commutes with $y$
   (`mem_pointCentralizer`). Hence the commutator $\kappa=e^{-1}x_Eex_E^{-1}$ lies in the
   kernel of $q$, which is represented by $i$ (`mem_range_kernelι_iff`), so $\kappa=w\,i$
   for a point $w$ of $Z$ over $E$.
   - $\kappa$ is central, since $i$ is central, and it is a commutator, so it lies in the
     derived subgroup (`derivedSubgroup_containsCommutators`). By
     `IsConnectedReductive.exists_pow_eq_one_of_mem_center_derived` there is an $N>0$ with
     $\kappa^N=1$, and $w^N=1$ because $i$ is a monomorphism.
   - At the unit section of $E$, $e$ is the unit, so $\kappa$ and therefore $w$ are trivial
     there.
   - $N$ is invertible because $F$ has characteristic zero. $Z$ is smooth, and it is
     separated as a closed subgroup of the affine $G$. Since $E$ is connected,
     `eq_one_of_pow_eq_one_of_connected_test`
     (module [`ConnectedTorsionTriviality`](../../../GroupScheme/ConnectedTorsionTriviality.md))
     gives $w=1$.

   So $\kappa=1$, that is, $e$ commutes with $x_E$. Hence the inclusion of $E$ factors
   through $C$ (`SubgroupFunctor.IsRepresentedBy.factorHom`). Since $E$ is connected, it
   factors further through $C^\circ$ (`IdentityComponent.factor`).

Steps 1 and 3 give the equality of subgroup functors.

## The connecting homomorphism

4. For $c\in D(F)$ choose a lift $g\in G(F)$ of its image in $Q(F)$
   (`CentralQuotient.surjective`). Then $g^{-1}xgx^{-1}$ lies in the kernel of $q$ on
   rational points, which is $i(Z(F))$ (`CentralQuotient.kernel`). It does not depend on
   the lift (`comm_eq_of_map_eq`): two lifts differ by a central translate
   (`CentralQuotient.same_section`). `exists_comm` packages this, and `delta0` takes the
   corresponding point of $Z(F)$, which is unique because $i$ is injective on points
   (`map_injective`). It is multiplicative by the identity
   $$(gg')^{-1}x(gg')x^{-1}=(g^{-1}xgx^{-1})\,(g'^{-1}xg'x^{-1}),$$
   which holds because the first factor on the right is central.
5. `delta0` is trivial on $D^\circ(F)$ (`delta0_eq_one_of_mem`): a lift of a point of
   $D^\circ(F)$ lies in $E(F)$, hence in $C^\circ(F)$ by step 3, so it commutes with $x$.
   Thus `delta0` factors through $B$ (`rationalComponentLift`). This gives $\delta$, and the
   normalization $i(\delta([c]))=g^{-1}xgx^{-1}$ holds by construction (`delta0_spec`).

## Exactness and counting

6. *$f$ is injective.* If $c_1\in C(F)$ maps into $D^\circ(F)$, then its image in $G(F)$ lies
   in $E(F)$, hence in $C^\circ(F)$ by step 3. Since the inclusion of $C$ is a monomorphism,
   $c_1\in C^\circ(F)$.
7. *$\ker\delta=\operatorname{im}f$.* A point of $C(F)$ is its own lift, and it commutes
   with $x$, so $\delta$ kills the image of $f$. Conversely, if $\delta([c])=1$, a lift $g$
   of $c$ commutes with $x$. So $g$ comes from a point $a$ of $C$
   (`mem_range_fullCentralizer_iff`), and $c$ is the image of $a$, because the inclusion of
   $D$ is a monomorphism.
8. *$\operatorname{im}\delta$ is `classStabilizer`.* $g^{-1}xg=i(\delta([c]))\,x$ for every
   lift $g$. Conversely, if $g^{-1}xg=i(z)x$, then $q(g)$ commutes with $y$, since $q$
   kills $i(z)$. So $q(g)$ is the image of some $c\in D(F)$, and $\delta([c])=z$.
9. *Counting.* $B$ is finite (`finite_rationalComponentQuotient`), so its image
   `classStabilizer` is finite. Lagrange's theorem
   (`Subgroup.card_eq_card_quotient_mul_card_subgroup`) for $\ker\delta$, the first
   isomorphism theorem (`QuotientGroup.quotientKerEquivRange`) and
   $A\cong\operatorname{im}f$ (`MonoidHom.ofInjective`) give
   $|B|=|A|\,|\operatorname{classStabilizer}|$.

## Relation to the sources

The statement page cites James Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`), §1 p. 13. In this proof the commutator of a lift with
$x$ is shown to be trivial on the connected group $E$ by step 3. That argument uses that the
torsion of $Z$ of invertible order is étale, together with the uniform exponent of the
intersection of the centre with the derived subgroup. It does not extend scalars to a
splitting field of $Z$.

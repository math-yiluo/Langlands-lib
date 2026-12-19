# Matching tame centralizers in the original measure coordinates

`tameCentralizers` proves [`TameCentralizersStatement`](TameCentralizers.md).
Let $J$ denote `toralTransport` over the tame field. The two charts $e,d$
are given at $X,Y$, whereas `toralCentralizers` compares charts at $X,JX$
after inclusion into the separable closure. The proof changes the second
chart and shows why the same reduction measure works in both charts.

## Aligning the representatives

By `MapsToralOrbits`, the equality $j([X])=[Y]$ gives $[JX]=[Y]$ in the
second Levi quotient. Thus `toralOrbit_eq_iff` supplies a Levi Weyl element
$w$ with $Y=JX\circ w^{-1}$. The matching of root lines in
`exists_matching_lines` and `toralTransport_zero_iff` shows that $JX$
is regular on every ambient root. If $v$ gives the same $Y$, evaluation
at $wx$ yields $JX(v^{-1}wx)=JX(x)$ for every character $x$. Since the
second ambient Weyl order is invertible, `toralRegular_free` forces
$v^{-1}w=1$. This proves uniqueness already from the representative equation.

## Conjugating the Galois action

Fix $\sigma$ and write the second chart's Galois action as $ab$, where
$a$ belongs to the Levi Weyl group and $b$ is the pinned action of
$\pi(\sigma)$. Conjugation by $b$ sends the reflection of a Levi root
to the reflection of its image, which is again a Levi root. Passing from
generators to the subgroup gives `leviWeyl_conj`. In the chart $d\circ w$,
`ToralChart.align` factors the action as
$$
 w^{-1}(ab)w = \bigl(w^{-1}a(bwb^{-1})\bigr)b.
$$
The factor in parentheses is in the Levi Weyl group. Evaluating the
rationality identity for $Y$ at $wx$ gives the identity for $JX$ at $x$.

`ToralUnits.map` carries the two index units and the unit $2$ to the
separable closure. `TameFrame.geometricPoint_transport` applies
`toralTransport_postcomp` to the field inclusion, and
`TameFrame.geometricPoint_regular` uses injectivity to preserve and reflect
nonvanishing on roots. The first ambient Weyl order also maps to a unit.
Now [`toralCentralizers`](ToralCentralizersProof.md) gives `CompatibleTori`
for $e,d\circ w$.

## Returning to the original measures

Write $W=1\otimes w$ on the rational character space. For each $\sigma$,
the actions in the two charts on the second torus satisfy
$L_{d,\sigma}W=W L_{d\circ w,\sigma}$ after extending scalars. Hence $W$ maps the inertia fixed space for
$d\circ w$ onto that for $d$. Their common dimension $r$ gives the same
mass $q^{-r/2}$ in both charts by `reductionMass_trans`.

[`pairedReductionHaar`](PairedReductionHaarProof.md) gives equality of the
masses for $e,d\circ w$, hence also for $e,d$. Choose $\mu_0,\nu_0$ by
[`reductionHaar`](ReductionHaarProof.md) in the original charts $e,d$.
The positive subgroup of the second torus is independent of its chart.
Since its prescribed mass is unchanged, $\nu_0$ satisfies `ReductionHaar`
for $d\circ w$ too. The last clause of `pairedReductionHaar` now pairs
$\mu_0,\nu_0$ in the aligned charts and writes every such matching pair
as $(c\mu_0,c\nu_0)$ with a common $c>0$.

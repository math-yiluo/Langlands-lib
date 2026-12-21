# A rational Borel through the prescribed torus

`Langlands.Endoscopy.Weighted.diagramIntegralChamber` proves
[`DiagramIntegralChamberStatement`](DiagramIntegralChamber.md). The same
rational cocharacter determines both the Borel and the positive system on the
absolute root datum. We keep the given inclusion $t\colon T\to D$ throughout.

## The two integral models

The generic and special fibres of the reductive model $N$ are connected
reductive. Transporting the generic assertion to $D$ by `N.genericIso` lets
us apply `IntegralModel.isQuasiSplit_of_reductive_model`. Thus $D$ is
quasi-split over $F$.

For the model $Q$ of $T$, `IntegralModel.isCommMonObj_group` extends
commutativity from the generic fibre. The commutative reductive model is a
relative torus by `relativeTorus_of_commutative_reductive`, so its special
fibre is a torus. Now
`IntegralModel.exists_isIso_genericSplitTorusHom_baseChangeUnramified`
gives a split torus whose generic map onto $T$ over `inertiaFixedField F`
is an isomorphism. Its inverse exhibits the required splitting. These two
arguments use the models separately. The hypothesis `Nonempty (Q.Hom N t)`
records the integral position of the inclusion and is unnecessary for these
conclusions or the subsequent construction over fields.

## A regular direction in the chosen parabolic

Maximal splitness gives a maximal split torus $A$ of $D$ whose inclusion
factors through $t$. The theorem `quasiSplitMaximalTorusCentralizer` identifies
$t$ with the full centralizer of $A$. Consequently
`TorusCentralizerTorusData.regularCocharacter` provides a rational
cocharacter $y$ of $T$ that is regular over $K=F^{\mathrm{sep}}$, where $T$
splits. Use `rootDatumExistence` on this same split maximal torus. Write $u$
for base change on cocharacters.

For every absolute root $\alpha$, set $x_\alpha=\langle\alpha,u(\nu)\rangle$
and $y_\alpha=\langle\alpha,u(y)\rangle$. The latter integers are nonzero.
Choose a natural upper bound $m$ for all $|y_\alpha|$ using finiteness of
the root index type. This works also for the empty root system. Set

$$
 n=m+1,\qquad \mathrm{reg}=y+n\nu.
$$

If $x_\alpha$ is positive, then $n x_\alpha\ge n>|y_\alpha|$. If it is
negative, then $n x_\alpha\le -n<-|y_\alpha|$. On the remaining roots the
pairing of $u(\mathrm{reg})$ is $y_\alpha$. Hence every pairing is nonzero,
and a nonnegative pairing with $u(\mathrm{reg})$ implies $x_\alpha\ge 0$.
The helper `exists_regular_multiple` proves these two consequences, and
`IsRootDatumOf` identifies the indexed pairings with those on the actual
roots of the inclusion over $K$.

## The Borel and the simple roots

Take the closed representative `Dynamic.Affine.parabolicHom` for
$P(\mathrm{reg})$ over $F$. It contains $T$ because $T$ centralizes its
cocharacter. Dynamic parabolics commute with base change, so
`regularCocharacterBorel` makes this representative a Borel over $K$. In
characteristic zero $K$ is algebraically closed. The Borel therefore stays
a Borel under the map to its algebraic closure, which is an isomorphism.
`IsGeometricBorelSubgroup.of_baseChange` reflects the geometric Borel
property to $F$. Over $K$, `relativeRootSignInclusions` applies to the
split maximal torus and gives $P(\mathrm{reg})_K\subseteq P(\nu)_K$ by the
pairing implication above. The target parabolic has a monic representative,
so `SubgroupFunctor.baseChange_le_range_iff` descends this inclusion along
the faithfully flat field extension.

Choose `IsRootDatumOf.regularCocharacterBase` for $u(\mathrm{reg})$ and
`RootPinning.ofSplitMaximalTorus` for that base. The torus identification
in the statement is the identity of $T$. Galois fixes $u(\mathrm{reg})$
because it comes from $F$, hence preserves positivity. The characterization
of simple roots as indecomposable positive roots gives stability of the
base via `RootPairing.Base.mem_support_equiv_iff_of_isPos`. Thus
`GaloisPinningData.starAction_eq_galoisAction` identifies the two actions.
Every simple root is positive on $u(\mathrm{reg})$, so the same pairing
implication gives nonnegativity on $u(\nu)$. The assertion concerns the
based root datum and requires no integral extension of the root vectors.

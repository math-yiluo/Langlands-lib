# Factoring induced evaluations through local tests

`Langlands.Stabilization.Ordinary.Local.parabolicTransfer` proves
[`ParabolicTransferStatement`](ParabolicTransfer.md) by combining two
arguments.

## Singular induction

Let $q$ be the quotient of $A.Q$ by the subspace of tests vanishing
near the source support. If $q C f=0$, then the ordinary evaluations of
$C f$ vanish on some neighbourhood. All entries of the regular matching
sum eventually vanish by the support hypothesis. Detection gives
vanishing of $U f$ as a stable germ. Thus $U^\vee\delta$ kills
$\ker(q C)$ for each local stable distribution $\delta$.
`LinearMap.range_dualMap_eq_dualAnnihilator_ker` writes the induced
functional as $(q C)^\vee\varphi$. The required ordinary distribution
is $q^\vee\varphi$.

When the transfer $T$ exists, `RowsNear.transfer_vanishing` makes
$T^\vee\delta$ local. The regular evaluation of $T C f$ is the same
matching row as for $U f$ by `dualMap_eval`. Detection therefore gives
vanishing of $U f-T C f$ in the stable local quotient. Applying $\delta$
proves the claimed equality of induced distributions.

## Vanishing

At each translate, killing every designated orbital distribution means
that their span lies in the kernel of evaluation at $f$. Rewrite that
span by `SpansInduced` and test the resulting supremum one Levi at a
time. This amounts to every local distribution killing the corresponding
constant term. The double annihilator criterion for a vector space over
a field gives precisely local vanishing of that constant term. Finally,
apply the inclusion proved in `singularInduction` and evaluate its
ordinary representative at the restricted test.

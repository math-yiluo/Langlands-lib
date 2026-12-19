# The identity component of a complex annihilator

`dualNeutralAnnihilator` proves [DualNeutralAnnihilatorStatement](DualNeutralAnnihilator.md).
Let $A$ be a subgroup of the cocharacter lattice $Y$ of a based root datum.
Write $S=A^\perp$ for its annihilator in $\operatorname{Hom}(Y,\mathbb C^\times)$,
with the topology induced by the evaluations at all $y\in Y$. This is the
lattice setting of the connected fixed-centre calculation in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §6.3, p. 170 after (20).

The proof identifies $S^0$ with $(A^{\rm sat})^\perp$ by two inclusions.

* If $ny\in A$ for some $n>0$, evaluation at $y$ maps $S$ continuously
  into the finite set of complex $n$-th roots of unity. Its image on the
  identity component is connected and contains $1$, hence equals $\{1\}$.
* Suppose $\chi$ is trivial on $A^{\rm sat}$. It descends to $Y/A$ and
  is trivial on the torsion subgroup. Indeed, a lift of a torsion element
  has a positive multiple in $A$. Here the Lean proof uses the additive
  order in the finite torsion subgroup of the finitely generated quotient.
  The lemma `exists_additive_log` of
  `Langlands.Endoscopy.LocalDuality.ComponentsProof` gives an additive
  logarithm on $Y/A$ by lifting from its free quotient by torsion.
  Pulling the logarithm back gives $l:Y\to\mathbb C$ vanishing on $A$.
  The characters $y\mapsto\exp(zl(y))$, with $z\in\mathbb C$, form a
  continuous family in $S$ since each evaluation is continuous. Its image
  is connected and contains both the identity at $z=0$ and $\chi$ at $z=1$.

Finally, `isFiniteRelIndex_latticeSaturation` gives finiteness of
$[A^{\rm sat}:A]$. Applying `annihilatorQuotient` to the inclusion
$A\le A^{\rm sat}$ proves that the identity component has finite index in $S$.

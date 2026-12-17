# Transport of the fixed coroot coefficient

`Langlands.Endoscopy.Weighted.coefficientTransport` proves
[`CoefficientTransportStatement`](CoefficientTransport.md) for two finite
common actions $\rho$ and $\sigma$ over the same rational isogeny $\psi$.

For each $g\in\Gamma$, equality of the two images on the first rational
character space supplies $d\in\Delta$ with the same action there. The pairs
of integral automorphisms attached to $g$ and $d$ both satisfy
`ψ.ActsTogether`. By the uniqueness part of
[`Isogeny.out12_faithful`](../Nonstandard/Out12Proof.md), the two pairs
coincide. Reversing the roles gives a matching $g$ for every $d$. This
argument needs no homomorphism between the two finite groups.

The proof applies `change_action` separately to each based datum. Every
fixed-point equation on integral cocharacters for one action also occurs
for the other. The two inclusions between the intersections of their
equalizers follow immediately. For any root subset $S$, intersecting this
common fixed submodule with the integral span of the coroots in $S$ and
then mapping into the rational space gives the same `invariantCoroots`
subgroup. This works even when $S$ is not stable under the actions.

Composing each action with `RootPairing.Equiv.weightHom` also gives equal
image subgroups. Their orders agree, and the Weyl group depends only on
the datum. Thus `GroupGoodAt` agrees on both sides. The remaining condition
in `CommonAction.GoodAt` is `ψ.LatticeCompatible p`, common to both actions.

Finally, the [lattice formula](../Nonstandard/LatticeCoefficient.md) uses
the relative index of the second fixed lattice against the image of the
first under `ψ.push`. Substituting the lattice equalities gives the same
index for the full root sets. The two equalities of geometric Levi subsets
give the same index for the Levis. Dividing the full index by the Levi
index proves equality of the corrected coefficients.

# Finite stabilizer fibers for unipotent densities

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, uses an invariant measure on a unipotent conjugacy class.
The class sees the full stabilizer. In the deformation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195, the quotient used to integrate a moving
orbit needs its own normalization. In particular the [twisted unit
integral](TwistedUnitIntegral.md) uses rational points of the identity
component. `DensityComponentsStatement` states two derived results for
this change of quotient. The file gives no proof.

## Counting left cosets

Let $A\le H\le M$ be closed subgroups of a second countable locally
compact Hausdorff group. Write $q_A,q_H$ for the left quotient maps.
Use a common ambient Haar measure and [orbit measures](../SimultaneousTransfer/Centralizer.md)
$m,n$ for $A,H$. This includes right invariance of the subgroup Haar
measures. Assume `Components`, so $A\backslash H$ is finite and the
Haar measures are compatible with counting measure on this space, after
transporting the measure on $A$ to the subgroup of $H$.

Suppose a measurable $f:X\to M$ satisfies $(q_H f)_*\rho=n.\nu$.
`ComponentSumStatement` gives
$$
 m.\nu=\sum_{i\in A\backslash H}
      \big(x\mapsto q_A(h_i f(x))\big)_*\rho,
$$
where $h_i$ represents $i$. This is [integration in stages](../../Analysis/Local/QuotientOrbitalInStages.md)
applied to indicators. The sum over the fiber depends only on the large
coset because changing a representative permutes the left cosets by right
translation. No normality or disjoint images of the maps from $X$ are
required. The formula uses the whole sum, without averaging by the index.

## Pulling back the density calculation

Take a moving orbit $P$ for $H$. Thus $H$ stabilizes every shift, lies
in the kernel of the character and preserves every weight on the left.
`MovingOrbit.restrict` keeps all data and restricts these properties to
$A$. In the setting of [the unipotent density calculation](DensityPiece.md),
assume a presentation $T$ for $n.\nu$, with continuous $j,k$, a root set
and Levi space, the height formulas, and the denominator and uniform bound
conditions on the extremal vectors. `DensityCoverStatement` gives a finite
cover by pieces for the restricted orbit on $m.\nu$.

The point of the continuity assumptions is that the presentation itself
requires measurability only after projection to the quotient. Taking a
slice at $n=1$ in the radical and a fixed compact parameter $y$, then
translating by $k(y)^{-1}$, gives measurability of $q_H r$. Such a $y$
exists since the quotient measure is nonzero. A measurable section of
$q_H$ gives a measurable lift $r_0$ of $q_H r$. Apply the counting formula
to $r_0(x)j(n)k(y)$. Each $h_i r_0(x)$ differs from $r(x)$ by left
multiplication by an element of $H$. The three invariances of $P$ thus
preserve the test identity and the height calculation in each presentation.
The density calculation gives a piece for each summand. This argument
does require invariance under the larger group. It does not address a
character nontrivial on that group.

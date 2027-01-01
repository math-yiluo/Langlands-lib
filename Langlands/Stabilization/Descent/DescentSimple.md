# Simultaneous normalization at the simple roots

In Mœglin–Waldspurger VII.5.2, p. 814, the modified action is required
to preserve a pinning of the connected centralizer. `DescentSimpleStatement`
is the torus calculation for imposing this requirement over an algebraically
closed field. It applies to the torus and the base of a `SplitPinning`.

For a simple root $i$ one expects a nonidentity distinguished point $x_i$
in its root subgroup. `DescentSimple.Marks` states precisely the two
properties used here. The torus orbits for different labels are disjoint,
and the stabilizer of $x_i$ is the kernel on points of the simple root
character. This is the behavior of the point with coordinate one under
root parametrizations, where the torus acts by scaling the coordinate.
No parametrization is constructed by the statement.

If each $y_i$ is a torus translate of $x_i$, one torus element sends
all $y_i$ back to $x_i$ simultaneously. A torus element permuting the
$x_i$ fixes the labels and is central in the group of points. These
claims are derived from independence of the simple roots and the
description of the centre by the root kernels, as in
`Endoscopy.Weighted.DiagramTorusComponentsProof`. They also cover the
empty base.

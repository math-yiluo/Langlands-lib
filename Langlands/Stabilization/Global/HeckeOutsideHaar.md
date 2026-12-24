# Projecting the outside unit onto a finite set of places

`HeckeOutsideHaarStatement` supplies a measure calculation for the
localization in Arthur, *The Endoscopic Classification of Representations*,
§3.5, p. 161, (3.5.9). The scalar is left explicit to allow independent
normalizations of the global measure and of the measure used for local
representations. This is a derived statement for the case of a trivial
central subgroup, as in the ordinary `HeckeDiscrete` data.

Take a product `B` at a finite set $S$ and write $u$ for its outside
factor. The central unit condition holds and $u$ is the indicator of the
open set of points whose finite coordinates outside $S$ belong to the
specified levels. This is an open set in the full adelic group. Its
intersection with the kernel of projection to $S$ is the compact set
`B.outsideUnits`. The unit test required by `ProductAt` represents $u$
on that kernel.

Use any topological group isomorphism from the product of the displayed
place groups to a second countable locally compact Hausdorff group $H$.
Let $p$ be projection followed by this isomorphism. For Haar measures
$M$ on the adelic group and $N$ on $H$ there exists $c>0$ such that

$$
 p_*(M|_{\{u\ne 0\}})=cN.
$$

The scalar includes the contribution of the complementary units. A
separate choice of test scalings is needed to cancel it in an integrated
trace formula.

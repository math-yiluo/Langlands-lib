# Chamber cells on a local Lie orbit

Fix a regular parameter and a class $c$ with representative $y_c$.
Let $H$ be the stabilizer of $y_c$ in the local group $G$, and $K$ the
compact open subgroup of integral points. `IntegralCosets` selects the
double cosets $HgK$ for which $g^{-1}y_c$ lies in the integral Lie
lattice, using the adjoint action. This test is invariant under replacing
$g$ by $hgk$ with $h\in H$ and $k\in K$.

The integral part of $H\backslash G$ is compact by closedness of the
orbit and the compact orbit lattice theorem. The images of $gK$ are
pairwise disjoint open sets indexed by double cosets. A finite subcover
of the integral part therefore contains every selected cell. Each cell
is compact as a continuous image of $K$, and has finite quotient measure.

`localCells` takes these sets as the [chamber cells](ChamberCells.md).
The density vanishes off their union. On a selected cell the unit test
is one, so `localCells_mass` gives its integrated density as
$$
 \nu_c(HgK)\,\chi(c)\,\operatorname{lieDiscriminantFactor}(y_c),
$$
where $HgK$ denotes its image in the left quotient.
For the chamber differences one first passes to the
[function on the quotient](LocalChamberDifference.md) and then uses
right $K$-invariance of each parabolic height. This controls the
differences even when the chosen lifts of the two quotient points are
unrelated. `globalCells` retains these cells under the
[restriction and degree scaling](GlobalPlaceWeight.md) at a global place.

# Lifting tests for the dual torus

`TorusLiftStatement` compares the two descriptions of the obstruction
group in Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§§4.6 and 6.5, pp. 379 and 382. Let $T$ be the chosen maximal torus and $T_1$ its preimage
in the simply connected cover. Assume given the Galois-equivariant
lattice identification `IsLatticeComparison` from $X_*(T_1)$ to the
relative lattice for $T\to G_0$.

Pullback along this identification preserves and reflects liftability to
a point of the larger dual torus fixed by the image of any homomorphism
to the absolute Galois group. In particular this applies to decomposition
homomorphisms at finite and real places. The global result identifies
the subgroup `liftable` in relative coordinates with the regular Kottwitz
group. The relative definition includes the geometric lifting condition.

Under `IsEllipticTorus`, passage from liftable points to their image on
components is bijective. The resulting isomorphism from `componentImage`
to the regular Kottwitz group is uniquely specified by its values on
those points. For `TorusTransporter.datum` this image is precisely
`SemisimpleDatum.obstructionGroup`.

# Classes of an induced real K-Levi space

Fix a real K-Levi space, including its support, parabolic pairs and rational
origins. Two induced K-spaces on it have the same tagged real points, even
if the simply connected presentations and the correcting elements differ.
`KLeviClassesStatement` asserts that they give the same geometric and stable
conjugacy relations. Geometric conjugacy also implies geometric conjugacy
of the images in the ambient K-space.

More precisely, let $m_{ij}$ be the simultaneous change of the comparisons
in `KLeviAssembly`. For a point $p$ of component $j$, left multiplication by
$m_{ij}$ identifies the two corrected conjugator sets in component $i$.
It preserves the value $p[y]$ and identifies the double coset relations.
The assertion for the values is an equality of geometric points, so it
also applies before requiring the Galois condition.

This is a consequence of the change of induced comparisons in the
construction of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, I.3.5 (1), pp. 64–65, applied to the relations in
I.1.11, p. 16, and I.4.7, pp. 85–86. For stable conjugacy it uses the
corrected (st1) formulation of `KStable`.

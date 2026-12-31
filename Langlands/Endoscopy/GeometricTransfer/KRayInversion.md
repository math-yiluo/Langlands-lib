# Inversion on regular directions of a real K-space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.9, p. 139, uses regular inversion to detect infinitesimal expansions. This module obtains the bounded inverse formula required by `KInversion` from rational transversals and normalized matching along a given family of rays. The finite inversion uses the separation argument of I.4.9.

## Geometric hypotheses on a single ray

For a real `KDiagram` with a system of local test quotients `F`, `RayData` specifies a finite set of source curves $p_k$ with one distinguished column $i$ agreeing with the source ray. It gives a finite set of stable rays above the prescribed corresponding supports, together with regular matching points agreeing with these rays for small positive parameters. Each stable ray can have its own elliptic datum and several rays can use the same datum.

For sufficiently small positive $t$, the columns are distinct and give exactly the tagged rational representatives in every matching row. The two index sets have equal cardinalities and there are row permutations separating the ratios of the transfer factors for distinct columns. The determinant root $r_j$ is fixed for each row across all columns, and the centralizer index $m$ of the distinguished column is constant. Only the inverse factors in this column must be bounded. `RealRoot.Branch.Chart.inverseBounded` supplies such bounds for factors identified with the real chart expression on curves converging to zero and eventually regular.

## The inverse germ

`RayData.matrices` applies `KDiagram.exists_block` pointwise on the intersection of these eventual conditions. For row $j$, its inverse entry at column $i$ is

$$w_j(t)=\frac{m}{|I|} r_j^{-1}\Delta(\delta_j(t),p_i(t))^{-1}.$$

If the continuous test maps satisfy the matching equations, `RayData.formula` uses `KDiagram.enumerates` and `Matching.Enumerates.eval` to identify all rows of the forward matrix at $t$. Applying the left inverse and reading column $i$ gives the source value as the sum of the target values with weights $w_j(t)$. Only the inverse entry is needed, so no continuous selection of matrices or row permutations is required.

`RayData.inversion` uses the bound on each inverse factor to show $w_j=O(1)$. Given a family of source rays over `KOrbital.locus O` for the source support of `Z.Fibers s O` whose Taylor coefficients separate the source localization, `directionsOfRows` supplies `Fibers.Directions` for the local injection argument. Existence of such a separating family and the matching data along it remain hypotheses.

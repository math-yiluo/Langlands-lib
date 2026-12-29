# The radical determinant on equisingular support

`RadicalSupportLaws` is a geometric consequence of the setting of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2(1), p. 185. It concerns the equisingular support used
in II.2.3, pp. 262–263, and II.2.10, pp. 273–274. Fix the twisted
Levi chart $j$ and write $A_y$ for the action of $j(y)$ on the Lie
algebra of the unipotent radical. The function under consideration is

$$d(y)=\det_F(1-A_y).$$

This is a field element. Its relation to the normalized Jacobian in
`LeviCoordinates` is
$|d(y)|_F=|\det_F A_y|_F\,|\det_F(1-A_y^{-1})|_F$ with
residue-normalized absolute value. Thus nonvanishing is equivalent
to positivity of that Jacobian. By `EquisingularNeighborhoodLaws`
this detects the factorization of the connected ambient centralizer
through the Levi.

The function is continuous and invariant by rational twisted
conjugation. A commuting unipotent factor does not change its value,
including when the determinant is zero. On points strongly regular
in the Levi and the ambient group it is nonzero.

For a set contained in finitely many rational twisted conjugacy
classes its image is finite and is unchanged upon taking the closure.
For a rational equisingular semisimple class $O$ it has one nonzero
value throughout the closure of `overSemisimple M.α O`, including
points with unipotent part. These assertions concern points in the
non-archimedean topology and require no choice of a continuous
Jordan decomposition.

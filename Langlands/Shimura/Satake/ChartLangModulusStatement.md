# The Lang modulus of a regular diagonal chart point

The \(E\)-algebra structure on \(A\) is induced by the tower \(E\to K\to A\).

`ChartLangModulusStatement c hp` takes a standard unramified chart `c` of the unitary similitude group at the rational prime \(p\), with matrix size \(n\), and the hypothesis `hp` that \(p\) is unramified in \(K\). Write \(F=\mathbb{Q}_p\). Let `t : c.torus` be a point of its diagonal torus in the similitude group, so that its multiplier need not be \(1\). Suppose that its chart coordinates at each place \(w\) of \(K\) above \(p\) form the diagonal matrix with entries \(a_{w,1},\dots,a_{w,n}\in F^\times\), embedded in \(K_w\) (`HasChartDiagonal c t a`). Suppose also that the entries are pairwise distinct at each place. The statement asserts two things.

* On each skew height block `chartSkewHeight c d` there is an \(F\)-linear automorphism `D d` acting by \(X\mapsto X-t^{-1}Xt\). This is the linear part of the unipotent Lang map from `ChartUnipotentTriangularStatement`.
* The square of `chartBlocksModulus c D` is \(\prod_w\prod_{i<j}\lvert 1-a_{w,j}/a_{w,i}\rvert_F^{\,f_w}\). Here `chartBlocksModulus c D` is the product over the blocks of the Haar modulus of the determinant of `D d`, \(\lvert\cdot\rvert_F\) is the normalized absolute value of \(F\), and \(f_w\) is the inertia degree of \(w\).

Because \(p\) is unramified, \(f_w\) is the degree of \(K_w\) over \(F\). Each factor is therefore the normalized absolute value of \(1-a_{w,j}/a_{w,i}\) in \(K_w\).

This is the chart calculation of the determinant factor in Cartier's orbital integral argument for Weyl invariance of the Satake transform. There, the factor \(\Delta(m)\) of the integration formula (13) (§4.1, printed p. 145) enters the orbital integral formula (21) through \(D(m)=\Delta(m)\delta(m)^{-1/2}\), in step (B) of the proof of Theorem 4.1 (printed p. 147). The chart map uses \(1-\operatorname{Ad}(t^{-1})\) rather than Cartier's \(\operatorname{Ad}(t)-1\) of formula (12), so the formula computes \(\Delta(t^{-1})\). Since \(\Delta(t)=\delta(t)\Delta(t^{-1})\), this is the factor in \(D(t)=\Delta(t^{-1})\delta(t)^{1/2}\). The statement specializes the linear parts in `ChartUnipotentTriangularStatement` to diagonal chart coordinates. The square expresses the determinant on the full upper triangular coordinates as the product of the determinants on the two isomorphic involution eigenspaces.

## Reference

P. Cartier, “Representations of p-adic groups: a survey,” in *Automorphic Forms, Representations and L-functions*, Proceedings of Symposia in Pure Mathematics 33, Part 1, 1979, §4.1, p. 145, and §4.2, proof of Theorem 4.1, step (B), p. 147.

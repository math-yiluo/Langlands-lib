# Torus conjugation on the complex upper unipotent group

This module computes the Jacobian of conjugation by a diagonal matrix on the upper unipotent group
\(N\) of \(\mathrm{GL}_d(\mathbb C)\), for the entry-product Haar measure `entryHaar ν d` built from an
additive Haar measure \(\nu\) on \(\mathbb C\). It is a standard change of variables, used for the left
covariance of intertwining integrals.

For \(t=\operatorname{diag}(a)\) with \(a\in(\mathbb C^\times)^d\):

- `diagonalUnits_inv_conj_mem`: \(t^{-1}ut\in N\) for \(u\in N\); `conjDiag a u` is this element and
  `conjDiag_val` records its value;
- `entryScale a (i, j)` is \(a_i^{-1}a_j\), and `upperEntryCoordinates_conjDiag` says that the
  \((i,j)\) entry of \(t^{-1}ut\) is \(a_i^{-1}a_j u_{ij}\);
- `entryScaleEquiv a` is the real-linear automorphism \(x_{ij}\mapsto a_i^{-1}a_jx_{ij}\) of the entry
  coordinates, with `entryScaleEquiv_apply`. `conjDiag_eq` says that `conjDiag a` reads in
  coordinates as this map, and `det_entryScaleEquiv` computes its real determinant as
  \(\prod_{i<j}|a_i^{-1}a_j|^2\). Multiplication by \(z\) on \(\mathbb C\cong\mathbb R^2\) has determinant
  \(|z|^2\);
- `integral_conjDiag`: for every \(F:N\to E\),
  \[\int_N F(t^{-1}ut)\,du=\Bigl(\prod_{i<j}|a_i^{-1}a_j|^2\Bigr)^{-1}\int_N F(u)\,du .\]

The proof of `integral_conjDiag` pushes the integral to the entry coordinates, where
`entryHaar ν d` is the image of the product measure `upperEntryProductMeasure ν d`. It then applies
Mathlib's `Measure.map_linearMap_addHaar_eq_smul_addHaar` to the linear map `entryScaleEquiv a`.

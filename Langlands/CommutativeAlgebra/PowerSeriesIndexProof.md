# Length and determinant over a power series ring

`Langlands.CommutativeAlgebra.powerSeriesIndex` proves
`PowerSeriesIndexStatement`. The application is the change of lattice in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.6.3, printed p. 46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The argument here is a direct module calculation.

Put $O=K[[t]]$. The injection identifies the source with the image, which
has full rank in the target. `Submodule.quotientEquivPiSpan` presents its
cokernel as the product of $O/(a_i)$ for the nonzero Smith coefficients.
`powerSeries_span_eq_pow` factors each series into a power of $t$ and a unit,
so the DVR length of each summand is its order. Length adds on finite
products.

To compare determinants, identify the target with the image twice. One
identification uses the given bases and the original map. The other sends
the ambient Smith basis to the Smith basis of the image. After composition
with the inclusion, their matrices in the corresponding ambient bases are
the given matrix and a diagonal matrix. The endomorphism determinants are
associated by `LinearMap.associated_det_comp_equiv`. Hence the determinant
order is the sum of the orders of the Smith coefficients and is finite.

Finally `powerSeries_length_eq` uses `IsLocalRing.length_restrictScalars`.
The map on residue fields is surjective by the constant coefficient
identification, so its length factor is one. The cokernel has finite length
over $K$, hence is finite dimensional, and this length is its dimension.
